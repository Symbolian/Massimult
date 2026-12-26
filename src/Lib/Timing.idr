-- Lib.Timing : Timing of idris code

module Lib.Timing

import System.Clock
%default total

export
timing : Clock Duration -> IO Double
timing timeBefore = do
  timeAfter <- clockTime Duration
  let millisecondsBefore =
      ((fromInteger (nanoseconds timeBefore)) / 1000000.0) + ((fromInteger (seconds timeBefore)) * 1000.0)
  let millisecondsAfter =
      ((fromInteger (nanoseconds timeAfter)) / 1000000.0) + ((fromInteger (seconds timeAfter)) * 1000.0)
  pure (millisecondsAfter - millisecondsBefore)
