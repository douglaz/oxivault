/// Why the updater does not install.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Problem {
    /// The file is too short or too long to hold one image for this device.
    Size,
    /// The file has ended early, or more came than it has.
    Incomplete,
    /// The file is not a DfuSe file with one image in it.
    NoDfuSe,
    /// The image belongs to another place in the memory, so it is for another device.
    OtherPlace,
    /// The check sum of the file is wrong.
    CheckSum,
    /// The memory does not hold what the file has.
    Memory,
    /// The image has no header of this vendor's devices.
    NoFirmware,
    /// The boot program does not take this length, or the header has another one.
    Length,
    /// The header does not allow the Coldcard Q.
    OtherDevice,
    /// The boot program has no key with this number.
    UnknownKey,
    /// A developer's image that would lock out the official ones for good.
    ForbidsOlder,
    /// The signature is wrong.
    Signature,
    /// Both parts of a PIN have 2 to 6 digits.
    NoPin,
    /// This is not the time for it. A mistake of the caller.
    OutOfTurn,
}
