// Keep the generated HACL* source unchanged. Its static point and scalar
// operations are available only inside this translation unit.
#include "Hacl_K256_ECDSA.c"

// BIP-340, Verification. All inputs to this function are public.
// The glue here is outside the verification of the generated code.
bool oxivault_schnorr(uint8_t *pk, uint8_t *challenge, uint8_t *signature)
{
    uint8_t even[33] = { 2 }, raw[64], affine[64];
    uint64_t point[15], result[15], s[4], e[4], z[5];
    memcpy(even + 1, pk, 32);
    if (!Hacl_K256_ECDSA_public_key_compressed_to_raw(raw, even) ||
        !load_point_vartime(point, raw))
        return false;

    // The ECDSA scalar loader also rejects zero. BIP-340 allows it.
    if (!load_qelem_vartime(s, signature + 32) && !is_qelem_zero_vartime(s))
        return false;
    load_qelem_modq(e, challenge);
    point_negate_conditional_vartime(point, true);
    // The combined multiplication uses a large table on the stack.
    // Keep the two single products separate on small devices.
    uint64_t left[15], right[15];
    point_mul_g(left, s);
    // HACL* represents e in four little-endian limbs. Double and add
    // from the high bit. The branch here is on the public challenge.
    Hacl_Impl_K256_Point_make_point_at_inf(right);
    for (int i = 255; i >= 0; --i) {
        Hacl_Impl_K256_PointDouble_point_double(right, right);
        if ((e[i / 64] >> (i % 64)) & 1)
            Hacl_Impl_K256_PointAdd_point_add(right, right, point);
    }
    Hacl_Impl_K256_PointAdd_point_add(result, left, right);

    Hacl_K256_Field_fnormalize(z, result + 10);
    if (Hacl_K256_Field_is_felem_zero_vartime(z))
        return false;
    Hacl_Impl_K256_Point_point_store(affine, result);
    // Exact comparison with a canonical x also excludes r >= p.
    return (affine[63] & 1) == 0 && memcmp(affine, signature, 32) == 0;
}
