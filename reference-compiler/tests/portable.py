"""What the tests assume of the operating system, in one place: the limits they put on a child process,
and whether the host has them."""

import os
import resource
import sys

# macOS rejects any `RLIMIT_AS` below hundreds of gigabytes, as every process there reserves a huge
# range, so an address-space limit can be set there only so high that it limits nothing.
ADDRESS_SPACE_LIMITS = sys.platform != "darwin"


def limit_address_space(size: int) -> None:
    """Cap this process's address space at `size` bytes, for a `preexec_fn`; where the system cannot,
    a runaway child is bounded by the time limit alone."""
    if ADDRESS_SPACE_LIMITS:
        resource.setrlimit(resource.RLIMIT_AS, (size, size))

# A device that fails every write with ENOSPC; Linux has it, macOS does not.
HAS_DEV_FULL = os.path.exists("/dev/full")

# The linker's `--wrap`, which the tests use to count a program's calls of `malloc` and `read`, is GNU ld's.
LINKER_WRAPS = sys.platform != "darwin"
