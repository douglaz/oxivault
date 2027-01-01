//! What [`Device`](oxivault_signer_screen::Device) wants from a card, for any hardware that can read and
//! write its blocks.
#![no_std]
#![forbid(unsafe_code)]

use oxivault_signer_files::{Blocks, CardError, Store, Volume, WriteError, BLOCK};
use oxivault_signer_screen::{card_name, File, FileError, Files, Name};

/// Looks for files of the kind the screen requested.
pub fn list(card: &mut impl Blocks, volume: &Volume, files: &mut Files) -> Result<(), FileError> {
    files.clear();
    let listed = volume.each(card, |entry| {
        if let Some(name) = files.name(entry.name().map(char::from)) {
            let place = entry.place;
            files.add(File { name, place });
        }
        false
    });
    listed.map_err(file_error)
}

/// Reads a whole file of the list into the start of `memory` and gives its length.
pub fn read(
    card: &mut impl Blocks,
    volume: &Volume,
    file: &File,
    memory: &mut [u8],
) -> Result<usize, FileError> {
    let mut found = None;
    let looked = volume.each(card, |entry| {
        if entry.place == file.place {
            let name = card_name(entry.name().map(char::from));
            let same = name.is_some_and(|name| name.as_bytes() == file.name.as_bytes());
            found = same.then(|| entry.file());
        }
        entry.place >= file.place
    });
    looked.map_err(file_error)?;
    // Somebody may have put another card in.
    let found = found.ok_or(FileError::Changed)?;
    let size = found.size as usize;
    let memory = memory.get_mut(..size).ok_or(FileError::TooLarge)?;
    let mut reader = volume.read(&found);
    let mut block = [0; BLOCK];
    for part in memory.chunks_mut(BLOCK) {
        let next = reader.next(volume, card, &mut block);
        if !next.map_err(file_error)? {
            return Err(FileError::Broken);
        }
        part.copy_from_slice(&block[..part.len()]);
    }
    Ok(size)
}

/// Makes a new file, and reads it back.
pub fn save(
    card: &mut impl Store,
    volume: &Volume,
    name: &Name,
    bytes: &[u8],
) -> Result<(), FileError> {
    let created = volume.create(card, name.as_bytes(), bytes);
    created.map_err(|error| match error {
        WriteError::Card(error) => file_error(error),
        WriteError::Exists => FileError::Exists,
        WriteError::Full => FileError::Full,
        WriteError::Unsupported => FileError::OnlyReading,
        WriteError::TableTooLarge => FileError::TableTooLarge,
        WriteError::Different => FileError::NotWritten,
    })
}

pub fn file_error(error: CardError) -> FileError {
    match error {
        CardError::Missing => FileError::Missing,
        CardError::Strange | CardError::Broken => FileError::Broken,
        CardError::Locked => FileError::Locked,
        CardError::Format => FileError::Format,
    }
}
