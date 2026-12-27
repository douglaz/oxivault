use super::*;

/// Signs the usual file. Gives the answer and the memory for the file, which held 0xee before.
fn sign(curve: Pretends, space: usize) -> (Result<usize, Refusal>, Vec<u8>) {
    let (mut space, mut out) = (vec![Signature::EMPTY; space], vec![0xee; 2000]);
    let answer = Case::new().check(|review| {
        let request = review.ok().unwrap().decide(Decision::Approve).ok().unwrap();
        request.sign(&curve, &mut space, &mut out)
    });
    (answer, out)
}

/// DER wants the fewest bytes whose first bit is 0.
#[test]
fn writes_checked_signatures_in_der() {
    let number = |front: &[u8]| [vec![0; 32 - front.len()], front.to_vec()].concat();
    let long = [&[0x80][..], &[7; 31]].concat();
    let cases = [
        (
            &long[..],
            &[1][..],
            [&[0x30, 38, 2, 33, 0], &long[..], &[2, 1, 1]].concat(),
        ),
        (
            &long[1..],
            &[],
            [&[0x30, 36, 2, 31], &long[1..], &[2, 1, 0]].concat(),
        ),
        (
            &[0x7f],
            &[0x80, 0],
            vec![0x30, 8, 2, 1, 0x7f, 2, 3, 0, 0x80, 0],
        ),
    ];
    for (r, s, der) in cases {
        let signature = [number(r), number(s)].concat().try_into().ok();
        let (answer, out) = sign(
            Pretends {
                signature,
                accepts: true,
            },
            2,
        );
        let mut expected = Case::new();
        for (map, key) in [(0, 1), (1, 2)] {
            let name = [&[2][..], &[key; 33]].concat();
            expected.maps[map].push((name, [&der[..], &[1]].concat()));
        }
        assert!(out[..answer.ok().unwrap()] == expected.file());
    }
}

#[test]
fn writes_nothing_before_every_signature_is_checked() {
    let good = Pretends {
        signature: Some([1; 64]),
        accepts: true,
    };
    for (curve, space, reason) in [
        (
            Pretends {
                accepts: false,
                ..good
            },
            2,
            Refusal::BadSignature,
        ),
        (
            Pretends {
                signature: None,
                ..good
            },
            2,
            Refusal::InvalidKey,
        ),
        (good, 1, Refusal::SignatureSpaceTooSmall),
    ] {
        let (answer, out) = sign(curve, space);
        assert_eq!(answer.err(), Some(reason));
        assert!(out == [0xee; 2000]);
    }
}

#[test]
fn writes_the_file_back_with_signatures() {
    let signature = |byte: u8, length: usize| Signature {
        encoded: [byte; 72],
        length,
    };
    let signatures = [signature(0x30, 71), signature(0x31, 8)];
    let written = |case: &Case, signatures: &[Signature], room: usize| -> Result<_, Refusal> {
        let (file, mut out) = (case.file(), vec![0xee; room]);
        let psbt = Psbt::parse(&file)?;
        let length = signed::write(psbt, case.wallet(), signatures, &mut out)?;
        Ok(out[..length].to_vec())
    };
    let case = Case::new();
    let signed = written(&case, &signatures, 2000).unwrap();

    let mut expected = Case::new();
    let field = |key: u8, signature: Signature| {
        let name = [&[2][..], &[key; 33]].concat();
        (
            name,
            [&signature.encoded[..signature.length], &[1]].concat(),
        )
    };
    expected.maps[0].push(field(1, signatures[0]));
    expected.maps[1].push(field(2, signatures[1]));
    assert!(signed == expected.file());
    assert!(written(&case, &signatures, signed.len()).as_ref() == Ok(&signed));

    let refused = |signatures: &[Signature], room| written(&case, signatures, room).err();
    let small = Some(Refusal::OutputTooSmall);
    assert_eq!(refused(&signatures, signed.len() - 1), small);
    assert_eq!(refused(&signatures, 0), small);
    assert_eq!(
        refused(&signatures[..1], 2000),
        Some(Refusal::SignatureCount)
    );
    for wrong in [0, 7, 73, usize::MAX] {
        let signatures = [signatures[0], signature(0x30, wrong)];
        let length = Some(Refusal::SignatureLength);
        assert_eq!(refused(&signatures, 2000), length);
    }
    // One signature of the two is already there. Those of other keys do not matter.
    let mut half = Case::new();
    half.maps[0].push(field(2, signatures[0]));
    assert!(written(&half, &signatures, 2000).is_ok());
    half.maps[1].push(field(2, signatures[1]));
    let again = written(&half, &signatures, 2000);
    assert_eq!(again.err(), Some(Refusal::AlreadySigned));
}
