# Notes

Project created with `lake new feline exe` to create a new project that doesn't have the library scaffold.

In this project we make a limited version of the Unix `cat` tool.

## Concatenating Streams

Proper impl of cat can be used with infinite IO streams, such as `/dev/random`, which means we can't read all of the input to memory before outputting. We also don't want to go one character at a time because that is slow. So we will chunk the stdin into contiguous blocks.
