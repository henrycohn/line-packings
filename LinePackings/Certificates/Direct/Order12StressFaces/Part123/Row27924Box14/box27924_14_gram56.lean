module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram48_right.bind (run row27924Orientation.signs 2 0x91755471))).map Grid.toRows)
private def box27924_14_gram56_run0 : Option (Grid 12) := box27924_14_gram56_run0Rows.map Grid.ofRows
private theorem box27924_14_gram56_run0_eq : (box27924_14_gram48_right.bind (run row27924Orientation.signs 2 0x91755471)) = box27924_14_gram56_run0 := by decide +kernel

private theorem box27924_14_gram56_run : box27924_14_gram48_right.bind (run row27924Orientation.signs 2 0x91755471) = box27924_14_gram56_run0 :=
  box27924_14_gram56_run0_eq

private def box27924_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram56_run0 0 0 3 7 (83903200460906) false).map Grid.toRows)
private def box27924_14_gram56_left : Option (Grid 12) := box27924_14_gram56_leftRows.map Grid.ofRows
private theorem box27924_14_gram56_left_eq : splitChild? row27924Orientation.signs box27924_14_gram56_run0 0 0 3 7 (83903200460906) false = box27924_14_gram56_left := by decide +kernel

private def box27924_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram56_run0 0 0 3 7 (83903200460906) true).map Grid.toRows)
private def box27924_14_gram56_right : Option (Grid 12) := box27924_14_gram56_rightRows.map Grid.ofRows
private theorem box27924_14_gram56_right_eq : splitChild? row27924Orientation.signs box27924_14_gram56_run0 0 0 3 7 (83903200460906) true = box27924_14_gram56_right := by decide +kernel

private def box27924_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram56_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371))).map Grid.toRows)
private def box27924_14_gram57_run0 : Option (Grid 12) := box27924_14_gram57_run0Rows.map Grid.ofRows
private theorem box27924_14_gram57_run0_eq : (box27924_14_gram56_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371)) = box27924_14_gram57_run0 := by decide +kernel

private theorem box27924_14_gram57_run : box27924_14_gram56_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371) = box27924_14_gram57_run0 :=
  box27924_14_gram57_run0_eq

private def box27924_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram57_run0 0 0 1 7 (-81235828734905) false).map Grid.toRows)
private def box27924_14_gram57_left : Option (Grid 12) := box27924_14_gram57_leftRows.map Grid.ofRows
private theorem box27924_14_gram57_left_eq : splitChild? row27924Orientation.signs box27924_14_gram57_run0 0 0 1 7 (-81235828734905) false = box27924_14_gram57_left := by decide +kernel

private def box27924_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram57_run0 0 0 1 7 (-81235828734905) true).map Grid.toRows)
private def box27924_14_gram57_right : Option (Grid 12) := box27924_14_gram57_rightRows.map Grid.ofRows
private theorem box27924_14_gram57_right_eq : splitChild? row27924Orientation.signs box27924_14_gram57_run0 0 0 1 7 (-81235828734905) true = box27924_14_gram57_right := by decide +kernel

private def box27924_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram57_left.bind (run row27924Orientation.signs 12 0x32102130321021303210a784847121308173547182713271))).map Grid.toRows)
private def box27924_14_gram58_run0 : Option (Grid 12) := box27924_14_gram58_run0Rows.map Grid.ofRows
private theorem box27924_14_gram58_run0_eq : (box27924_14_gram57_left.bind (run row27924Orientation.signs 12 0x32102130321021303210a784847121308173547182713271)) = box27924_14_gram58_run0 := by decide +kernel

private theorem box27924_14_gram58_run : box27924_14_gram57_left.bind (run row27924Orientation.signs 12 0x32102130321021303210a784847121308173547182713271) = box27924_14_gram58_run0 :=
  box27924_14_gram58_run0_eq

private def box27924_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram58_run0 0 0 3 7 (74715727427206) false).map Grid.toRows)
private def box27924_14_gram58_left : Option (Grid 12) := box27924_14_gram58_leftRows.map Grid.ofRows
private theorem box27924_14_gram58_left_eq : splitChild? row27924Orientation.signs box27924_14_gram58_run0 0 0 3 7 (74715727427206) false = box27924_14_gram58_left := by decide +kernel

private def box27924_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram58_run0 0 0 3 7 (74715727427206) true).map Grid.toRows)
private def box27924_14_gram58_right : Option (Grid 12) := box27924_14_gram58_rightRows.map Grid.ofRows
private theorem box27924_14_gram58_right_eq : splitChild? row27924Orientation.signs box27924_14_gram58_run0 0 0 3 7 (74715727427206) true = box27924_14_gram58_right := by decide +kernel

private def box27924_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram58_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190a2b6b2a692a5a574a174ba53a352a891a791a391a781a2815287a574a17495738573b2739273827391739073b753a79153413270a18497839173817343717031))).map Grid.toRows)
private def box27924_14_gram59_run0 : Option (Grid 12) := box27924_14_gram59_run0Rows.map Grid.ofRows
private theorem box27924_14_gram59_run0_eq : (box27924_14_gram58_left.bind (run row27924Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190a2b6b2a692a5a574a174ba53a352a891a791a391a781a2815287a574a17495738573b2739273827391739073b753a79153413270a18497839173817343717031)) = box27924_14_gram59_run0 := by decide +kernel

private def box27924_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram59_run0.bind (run row27924Orientation.signs 15 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190))).map Grid.toRows)
private def box27924_14_gram59_run32 : Option (Grid 12) := box27924_14_gram59_run32Rows.map Grid.ofRows
private theorem box27924_14_gram59_run32_eq : (box27924_14_gram59_run0.bind (run row27924Orientation.signs 15 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190)) = box27924_14_gram59_run32 := by decide +kernel

private theorem box27924_14_gram59_run : box27924_14_gram58_left.bind (run row27924Orientation.signs 47 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190a2b6b2a692a5a574a174ba53a352a891a791a391a781a2815287a574a17495738573b2739273827391739073b753a79153413270a18497839173817343717031) = box27924_14_gram59_run32 :=
  run_from_eq row27924Orientation.signs 32 15 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190a2b6b2a692a5a574a174ba53a352a891a791a391a781a2815287a574a17495738573b2739273827391739073b753a79153413270a18497839173817343717031 box27924_14_gram59_run0_eq (box27924_14_gram59_run32_eq)

def box27924_14_gram59 : Tree 12 := .close 47 0x321021a932b7a2b6b2a692a5a574a174ba53ba62a352a791a391a2812190a2b6b2a692a5a574a174ba53a352a891a791a391a781a2815287a574a17495738573b2739273827391739073b753a79153413270a18497839173817343717031
private theorem box27924_14_gram59_checked : box27924_14_gram59.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram59_run (by decide +kernel)

private def box27924_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram58_right.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a3526052a891a791a781a28121303210b3975097a395a184a574a174957391739073b753a7918471403121305287a184978385738273917381735371437132717031))).map Grid.toRows)
private def box27924_14_gram60_run0 : Option (Grid 12) := box27924_14_gram60_run0Rows.map Grid.ofRows
private theorem box27924_14_gram60_run0_eq : (box27924_14_gram58_right.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a3526052a891a791a781a28121303210b3975097a395a184a574a174957391739073b753a7918471403121305287a184978385738273917381735371437132717031)) = box27924_14_gram60_run0 := by decide +kernel

private def box27924_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram60_run0.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a352))).map Grid.toRows)
private def box27924_14_gram60_run32 : Option (Grid 12) := box27924_14_gram60_run32Rows.map Grid.ofRows
private theorem box27924_14_gram60_run32_eq : (box27924_14_gram60_run0.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a352)) = box27924_14_gram60_run32 := by decide +kernel

private def box27924_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram60_run32.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021))).map Grid.toRows)
private def box27924_14_gram60_run64 : Option (Grid 12) := box27924_14_gram60_run64Rows.map Grid.ofRows
private theorem box27924_14_gram60_run64_eq : (box27924_14_gram60_run32.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021)) = box27924_14_gram60_run64 := by decide +kernel

private def box27924_14_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram60_run64.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395))).map Grid.toRows)
private def box27924_14_gram60_run96 : Option (Grid 12) := box27924_14_gram60_run96Rows.map Grid.ofRows
private theorem box27924_14_gram60_run96_eq : (box27924_14_gram60_run64.bind (run row27924Orientation.signs 32 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395)) = box27924_14_gram60_run96 := by decide +kernel

private def box27924_14_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram60_run96.bind (run row27924Orientation.signs 10 0x312021a992b732b7a2b6b2a692a5a574a1749174))).map Grid.toRows)
private def box27924_14_gram60_run128 : Option (Grid 12) := box27924_14_gram60_run128Rows.map Grid.ofRows
private theorem box27924_14_gram60_run128_eq : (box27924_14_gram60_run96.bind (run row27924Orientation.signs 10 0x312021a992b732b7a2b6b2a692a5a574a1749174)) = box27924_14_gram60_run128 := by decide +kernel

private theorem box27924_14_gram60_run : box27924_14_gram58_right.bind (run row27924Orientation.signs 138 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a3526052a891a791a781a28121303210b3975097a395a184a574a174957391739073b753a7918471403121305287a184978385738273917381735371437132717031) = box27924_14_gram60_run128 :=
  run_from_eq row27924Orientation.signs 32 106 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a3526052a891a791a781a28121303210b3975097a395a184a574a174957391739073b753a7918471403121305287a184978385738273917381735371437132717031 box27924_14_gram60_run0_eq (run_from_eq row27924Orientation.signs 32 74 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a352 box27924_14_gram60_run32_eq (run_from_eq row27924Orientation.signs 32 42 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021 box27924_14_gram60_run64_eq (run_from_eq row27924Orientation.signs 32 10 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395 box27924_14_gram60_run96_eq (box27924_14_gram60_run128_eq))))

def box27924_14_gram60 : Tree 12 := .close 138 0x312021a992b732b7a2b6b2a692a5a574a1749174b27395b2ba62b73292a1a28194a0a790a590a190ba40a7402130b397a2b6b2a6b475b27392738273b073ba53b092ba62a062a352b73260a9b397a2b6b2a6a395a574b273ba53a072ba62a352b732a091a781a28196203210b397b2a692a5a395a574a17492738273ba53b753b25360b2a072ba62a352a891a791a781a2815021967021303210b397b2a6a395a574a1748273b073ba53b753b25376a2ba62a352a891a791a781a28121303210b397b2a6a395a574a1748273ba53b753b253a3526052a891a791a781a28121303210b3975097a395a184a574a174957391739073b753a7918471403121305287a184978385738273917381735371437132717031
private theorem box27924_14_gram60_checked : box27924_14_gram60.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram60_run (by decide +kernel)

def box27924_14_gram58 : Tree 12 := .split 12 0x32102130321021303210a784847121308173547182713271 3 7 (74715727427206) box27924_14_gram59 box27924_14_gram60
private theorem box27924_14_gram58_checked : box27924_14_gram58.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram58_run box27924_14_gram58_left_eq box27924_14_gram58_right_eq box27924_14_gram59_checked box27924_14_gram60_checked

private def box27924_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram57_right.bind (run row27924Orientation.signs 8 0xa7848471a04140318173547143717031))).map Grid.toRows)
private def box27924_14_gram61_run0 : Option (Grid 12) := box27924_14_gram61_run0Rows.map Grid.ofRows
private theorem box27924_14_gram61_run0_eq : (box27924_14_gram57_right.bind (run row27924Orientation.signs 8 0xa7848471a04140318173547143717031)) = box27924_14_gram61_run0 := by decide +kernel

private theorem box27924_14_gram61_run : box27924_14_gram57_right.bind (run row27924Orientation.signs 8 0xa7848471a04140318173547143717031) = box27924_14_gram61_run0 :=
  box27924_14_gram61_run0_eq

private def box27924_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram61_run0 0 0 3 7 (74715727427206) false).map Grid.toRows)
private def box27924_14_gram61_left : Option (Grid 12) := box27924_14_gram61_leftRows.map Grid.ofRows
private theorem box27924_14_gram61_left_eq : splitChild? row27924Orientation.signs box27924_14_gram61_run0 0 0 3 7 (74715727427206) false = box27924_14_gram61_left := by decide +kernel

private def box27924_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram61_run0 0 0 3 7 (74715727427206) true).map Grid.toRows)
private def box27924_14_gram61_right : Option (Grid 12) := box27924_14_gram61_rightRows.map Grid.ofRows
private theorem box27924_14_gram61_right_eq : splitChild? row27924Orientation.signs box27924_14_gram61_run0 0 0 3 7 (74715727427206) true = box27924_14_gram61_right := by decide +kernel

private def box27924_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram61_left.bind (run row27924Orientation.signs 32 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781a281a2b6a395ba84a184a084a574a174b8739573b273927382735273917321739073b753a791847153413270b475a1849783917381738073b753537143717031))).map Grid.toRows)
private def box27924_14_gram62_run0 : Option (Grid 12) := box27924_14_gram62_run0Rows.map Grid.ofRows
private theorem box27924_14_gram62_run0_eq : (box27924_14_gram61_left.bind (run row27924Orientation.signs 32 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781a281a2b6a395ba84a184a084a574a174b8739573b273927382735273917321739073b753a791847153413270b475a1849783917381738073b753537143717031)) = box27924_14_gram62_run0 := by decide +kernel

private def box27924_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram62_run0.bind (run row27924Orientation.signs 16 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781))).map Grid.toRows)
private def box27924_14_gram62_run32 : Option (Grid 12) := box27924_14_gram62_run32Rows.map Grid.ofRows
private theorem box27924_14_gram62_run32_eq : (box27924_14_gram62_run0.bind (run row27924Orientation.signs 16 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781)) = box27924_14_gram62_run32 := by decide +kernel

private theorem box27924_14_gram62_run : box27924_14_gram61_left.bind (run row27924Orientation.signs 48 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781a281a2b6a395ba84a184a084a574a174b8739573b273927382735273917321739073b753a791847153413270b475a1849783917381738073b753537143717031) = box27924_14_gram62_run32 :=
  run_from_eq row27924Orientation.signs 32 16 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781a281a2b6a395ba84a184a084a574a174b8739573b273927382735273917321739073b753a791847153413270b475a1849783917381738073b753537143717031 box27924_14_gram62_run0_eq (box27924_14_gram62_run32_eq)

def box27924_14_gram62 : Tree 12 := .close 48 0xa092a072907292a1a0912190921021a9a2b692a5a574a174ba53a352a791a781a281a2b6a395ba84a184a084a574a174b8739573b273927382735273917321739073b753a791847153413270b475a1849783917381738073b753537143717031
private theorem box27924_14_gram62_checked : box27924_14_gram62.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram62_run (by decide +kernel)

private def box27924_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram61_right.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5a395a295ba84a184a574a17495738573b2739273827391739073b753a791a2818471534132702130b397b475a184978391738173b75353714371327170313270))).map Grid.toRows)
private def box27924_14_gram63_run0 : Option (Grid 12) := box27924_14_gram63_run0Rows.map Grid.ofRows
private theorem box27924_14_gram63_run0_eq : (box27924_14_gram61_right.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5a395a295ba84a184a574a17495738573b2739273827391739073b753a791a2818471534132702130b397b475a184978391738173b75353714371327170313270)) = box27924_14_gram63_run0 := by decide +kernel

private def box27924_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram63_run0.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5))).map Grid.toRows)
private def box27924_14_gram63_run32 : Option (Grid 12) := box27924_14_gram63_run32Rows.map Grid.ofRows
private theorem box27924_14_gram63_run32_eq : (box27924_14_gram63_run0.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5)) = box27924_14_gram63_run32 := by decide +kernel

private def box27924_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram63_run32.bind (run row27924Orientation.signs 6 0x312021a932b7a2b6b2a692a5))).map Grid.toRows)
private def box27924_14_gram63_run64 : Option (Grid 12) := box27924_14_gram63_run64Rows.map Grid.ofRows
private theorem box27924_14_gram63_run64_eq : (box27924_14_gram63_run32.bind (run row27924Orientation.signs 6 0x312021a932b7a2b6b2a692a5)) = box27924_14_gram63_run64 := by decide +kernel

private theorem box27924_14_gram63_run : box27924_14_gram61_right.bind (run row27924Orientation.signs 70 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5a395a295ba84a184a574a17495738573b2739273827391739073b753a791a2818471534132702130b397b475a184978391738173b75353714371327170313270) = box27924_14_gram63_run64 :=
  run_from_eq row27924Orientation.signs 32 38 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5a395a295ba84a184a574a17495738573b2739273827391739073b753a791a2818471534132702130b397b475a184978391738173b75353714371327170313270 box27924_14_gram63_run0_eq (run_from_eq row27924Orientation.signs 32 6 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5 box27924_14_gram63_run32_eq (box27924_14_gram63_run64_eq))

def box27924_14_gram63 : Tree 12 := .close 70 0x312021a932b7a2b6b2a692a5a574a174b273ba53ba62a352a791a781a2812190b3973297a2b6b2a692a5a395a574a174b273ba53b753ba62a352a891a791a781a2812190b3975287b2a692a5a395a295ba84a184a574a17495738573b2739273827391739073b753a791a2818471534132702130b397b475a184978391738173b75353714371327170313270
private theorem box27924_14_gram63_checked : box27924_14_gram63.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram63_run (by decide +kernel)

def box27924_14_gram61 : Tree 12 := .split 8 0xa7848471a04140318173547143717031 3 7 (74715727427206) box27924_14_gram62 box27924_14_gram63
private theorem box27924_14_gram61_checked : box27924_14_gram61.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram61_run box27924_14_gram61_left_eq box27924_14_gram61_right_eq box27924_14_gram62_checked box27924_14_gram63_checked

def box27924_14_gram57 : Tree 12 := .split 6 0xb89785979287437597835371 1 7 (-81235828734905) box27924_14_gram58 box27924_14_gram61
private theorem box27924_14_gram57_checked : box27924_14_gram57.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram57_run box27924_14_gram57_left_eq box27924_14_gram57_right_eq box27924_14_gram58_checked box27924_14_gram61_checked

private def box27924_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram56_right.bind (run row27924Orientation.signs 16 0x425143503210b397b753502121303210b39721303210b79397832173b7533271))).map Grid.toRows)
private def box27924_14_gram64_run0 : Option (Grid 12) := box27924_14_gram64_run0Rows.map Grid.ofRows
private theorem box27924_14_gram64_run0_eq : (box27924_14_gram56_right.bind (run row27924Orientation.signs 16 0x425143503210b397b753502121303210b39721303210b79397832173b7533271)) = box27924_14_gram64_run0 := by decide +kernel

private theorem box27924_14_gram64_run : box27924_14_gram56_right.bind (run row27924Orientation.signs 16 0x425143503210b397b753502121303210b39721303210b79397832173b7533271) = box27924_14_gram64_run0 :=
  box27924_14_gram64_run0_eq

private def box27924_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram64_run0 0 0 1 7 (-81235828734905) false).map Grid.toRows)
private def box27924_14_gram64_left : Option (Grid 12) := box27924_14_gram64_leftRows.map Grid.ofRows
private theorem box27924_14_gram64_left_eq : splitChild? row27924Orientation.signs box27924_14_gram64_run0 0 0 1 7 (-81235828734905) false = box27924_14_gram64_left := by decide +kernel

private def box27924_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram64_run0 0 0 1 7 (-81235828734905) true).map Grid.toRows)
private def box27924_14_gram64_right : Option (Grid 12) := box27924_14_gram64_rightRows.map Grid.ofRows
private theorem box27924_14_gram64_right_eq : splitChild? row27924Orientation.signs box27924_14_gram64_run0 0 0 1 7 (-81235828734905) true = box27924_14_gram64_right := by decide +kernel

private def box27924_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram64_left.bind (run row27924Orientation.signs 28 0xa2815271427121303210502121308620321082736173213063203210a7846052847121308193917380735043615254714371827132717031))).map Grid.toRows)
private def box27924_14_gram65_run0 : Option (Grid 12) := box27924_14_gram65_run0Rows.map Grid.ofRows
private theorem box27924_14_gram65_run0_eq : (box27924_14_gram64_left.bind (run row27924Orientation.signs 28 0xa2815271427121303210502121308620321082736173213063203210a7846052847121308193917380735043615254714371827132717031)) = box27924_14_gram65_run0 := by decide +kernel

private theorem box27924_14_gram65_run : box27924_14_gram64_left.bind (run row27924Orientation.signs 28 0xa2815271427121303210502121308620321082736173213063203210a7846052847121308193917380735043615254714371827132717031) = box27924_14_gram65_run0 :=
  box27924_14_gram65_run0_eq

private def box27924_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram65_run0 0 0 3 7 (93090673494605) false).map Grid.toRows)
private def box27924_14_gram65_left : Option (Grid 12) := box27924_14_gram65_leftRows.map Grid.ofRows
private theorem box27924_14_gram65_left_eq : splitChild? row27924Orientation.signs box27924_14_gram65_run0 0 0 3 7 (93090673494605) false = box27924_14_gram65_left := by decide +kernel

private def box27924_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram65_run0 0 0 3 7 (93090673494605) true).map Grid.toRows)
private def box27924_14_gram65_right : Option (Grid 12) := box27924_14_gram65_rightRows.map Grid.ofRows
private theorem box27924_14_gram65_right_eq : splitChild? row27924Orientation.signs box27924_14_gram65_run0 0 0 3 7 (93090673494605) true = box27924_14_gram65_right := by decide +kernel

private def box27924_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram65_left.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184a084a574a174957392739173b753a0626052a791a28184714031862161a8b3975097a184b79397839573827391738173617390738073b2535371437170318621))).map Grid.toRows)
private def box27924_14_gram66_run0 : Option (Grid 12) := box27924_14_gram66_run0Rows.map Grid.ofRows
private theorem box27924_14_gram66_run0_eq : (box27924_14_gram65_left.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184a084a574a174957392739173b753a0626052a791a28184714031862161a8b3975097a184b79397839573827391738173617390738073b2535371437170318621)) = box27924_14_gram66_run0 := by decide +kernel

private def box27924_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram66_run0.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184))).map Grid.toRows)
private def box27924_14_gram66_run32 : Option (Grid 12) := box27924_14_gram66_run32Rows.map Grid.ofRows
private theorem box27924_14_gram66_run32_eq : (box27924_14_gram66_run0.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184)) = box27924_14_gram66_run32 := by decide +kernel

private theorem box27924_14_gram66_run : box27924_14_gram65_left.bind (run row27924Orientation.signs 64 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184a084a574a174957392739173b753a0626052a791a28184714031862161a8b3975097a184b79397839573827391738173617390738073b2535371437170318621) = box27924_14_gram66_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184a084a574a174957392739173b753a0626052a791a28184714031862161a8b3975097a184b79397839573827391738173617390738073b2535371437170318621 box27924_14_gram66_run0_eq (box27924_14_gram66_run32_eq)

def box27924_14_gram66 : Tree 12 := .close 64 0x42a942a8a2b692a5a574ba53a372a281a72194a0a790a590b397a2b6a395a574a174b753ba43a062a352a791a2819471a721a59060a8b397a395b475a784a184a084a574a174957392739173b753a0626052a791a28184714031862161a8b3975097a184b79397839573827391738173617390738073b2535371437170318621
private theorem box27924_14_gram66_checked : box27924_14_gram66.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram66_run (by decide +kernel)

private def box27924_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram65_right.bind (run row27924Orientation.signs 25 0x42a8a2b6ba84b873b2738273a28184714271ba902130b098b897b397b475a184a084b7938193978391738073b753a0623271))).map Grid.toRows)
private def box27924_14_gram67_run0 : Option (Grid 12) := box27924_14_gram67_run0Rows.map Grid.ofRows
private theorem box27924_14_gram67_run0_eq : (box27924_14_gram65_right.bind (run row27924Orientation.signs 25 0x42a8a2b6ba84b873b2738273a28184714271ba902130b098b897b397b475a184a084b7938193978391738073b753a0623271)) = box27924_14_gram67_run0 := by decide +kernel

private theorem box27924_14_gram67_run : box27924_14_gram65_right.bind (run row27924Orientation.signs 25 0x42a8a2b6ba84b873b2738273a28184714271ba902130b098b897b397b475a184a084b7938193978391738073b753a0623271) = box27924_14_gram67_run0 :=
  box27924_14_gram67_run0_eq

def box27924_14_gram67 : Tree 12 := .close 25 0x42a8a2b6ba84b873b2738273a28184714271ba902130b098b897b397b475a184a084b7938193978391738073b753a0623271
private theorem box27924_14_gram67_checked : box27924_14_gram67.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram67_run (by decide +kernel)

def box27924_14_gram65 : Tree 12 := .split 28 0xa2815271427121303210502121308620321082736173213063203210a7846052847121308193917380735043615254714371827132717031 3 7 (93090673494605) box27924_14_gram66 box27924_14_gram67
private theorem box27924_14_gram65_checked : box27924_14_gram65.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram65_run box27924_14_gram65_left_eq box27924_14_gram65_right_eq box27924_14_gram66_checked box27924_14_gram67_checked

private def box27924_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram64_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471))).map Grid.toRows)
private def box27924_14_gram68_run0 : Option (Grid 12) := box27924_14_gram68_run0Rows.map Grid.ofRows
private theorem box27924_14_gram68_run0_eq : (box27924_14_gram64_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471)) = box27924_14_gram68_run0 := by decide +kernel

private theorem box27924_14_gram68_run : box27924_14_gram64_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471) = box27924_14_gram68_run0 :=
  box27924_14_gram68_run0_eq

private def box27924_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram68_run0 0 0 3 7 (93090673494605) false).map Grid.toRows)
private def box27924_14_gram68_left : Option (Grid 12) := box27924_14_gram68_leftRows.map Grid.ofRows
private theorem box27924_14_gram68_left_eq : splitChild? row27924Orientation.signs box27924_14_gram68_run0 0 0 3 7 (93090673494605) false = box27924_14_gram68_left := by decide +kernel

private def box27924_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram68_run0 0 0 3 7 (93090673494605) true).map Grid.toRows)
private def box27924_14_gram68_right : Option (Grid 12) := box27924_14_gram68_rightRows.map Grid.ofRows
private theorem box27924_14_gram68_right_eq : splitChild? row27924Orientation.signs box27924_14_gram68_run0 0 0 3 7 (93090673494605) true = box27924_14_gram68_right := by decide +kernel

private def box27924_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram68_left.bind (run row27924Orientation.signs 32 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b3975297329792a5a574a174a791a78121305297329792a5a295a574a174a7919475a784a184a174957392739173a791847192714031a1849783827391738173537143717031))).map Grid.toRows)
private def box27924_14_gram69_run0 : Option (Grid 12) := box27924_14_gram69_run0Rows.map Grid.ofRows
private theorem box27924_14_gram69_run0_eq : (box27924_14_gram68_left.bind (run row27924Orientation.signs 32 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b3975297329792a5a574a174a791a78121305297329792a5a295a574a174a7919475a784a184a174957392739173a791847192714031a1849783827391738173537143717031)) = box27924_14_gram69_run0 := by decide +kernel

private def box27924_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram69_run0.bind (run row27924Orientation.signs 32 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b39752973297))).map Grid.toRows)
private def box27924_14_gram69_run32 : Option (Grid 12) := box27924_14_gram69_run32Rows.map Grid.ofRows
private theorem box27924_14_gram69_run32_eq : (box27924_14_gram69_run0.bind (run row27924Orientation.signs 32 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b39752973297)) = box27924_14_gram69_run32 := by decide +kernel

private def box27924_14_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram69_run32.bind (run row27924Orientation.signs 8 0x90a490737092a072a721a790a2b692a5))).map Grid.toRows)
private def box27924_14_gram69_run64 : Option (Grid 12) := box27924_14_gram69_run64Rows.map Grid.ofRows
private theorem box27924_14_gram69_run64_eq : (box27924_14_gram69_run32.bind (run row27924Orientation.signs 8 0x90a490737092a072a721a790a2b692a5)) = box27924_14_gram69_run64 := by decide +kernel

private theorem box27924_14_gram69_run : box27924_14_gram68_left.bind (run row27924Orientation.signs 72 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b3975297329792a5a574a174a791a78121305297329792a5a295a574a174a7919475a784a184a174957392739173a791847192714031a1849783827391738173537143717031) = box27924_14_gram69_run64 :=
  run_from_eq row27924Orientation.signs 32 40 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b3975297329792a5a574a174a791a78121305297329792a5a295a574a174a7919475a784a184a174957392739173a791847192714031a1849783827391738173537143717031 box27924_14_gram69_run0_eq (run_from_eq row27924Orientation.signs 32 8 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b39752973297 box27924_14_gram69_run32_eq (box27924_14_gram69_run64_eq))

def box27924_14_gram69 : Tree 12 := .close 72 0x90a490737092a072a721a790a2b692a5a095a57492739073ba53b2537092a072a352a2818271a72121303210b39752973297509792a5a395a574a1749073b753a791a781a28121303210b3975297329792a5a574a174a791a78121305297329792a5a295a574a174a7919475a784a184a174957392739173a791847192714031a1849783827391738173537143717031
private theorem box27924_14_gram69_checked : box27924_14_gram69.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram69_run (by decide +kernel)

private def box27924_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram68_right.bind (run row27924Orientation.signs 32 0x92a5a295a574a7939273a753a543a592a352a281321052a9a2b692a5a395a574a1749573b2739273b753ba43a791a28152712130b397a395b475a184b79397839573827391738173b753537143713271))).map Grid.toRows)
private def box27924_14_gram70_run0 : Option (Grid 12) := box27924_14_gram70_run0Rows.map Grid.ofRows
private theorem box27924_14_gram70_run0_eq : (box27924_14_gram68_right.bind (run row27924Orientation.signs 32 0x92a5a295a574a7939273a753a543a592a352a281321052a9a2b692a5a395a574a1749573b2739273b753ba43a791a28152712130b397a395b475a184b79397839573827391738173b753537143713271)) = box27924_14_gram70_run0 := by decide +kernel

private def box27924_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram70_run0.bind (run row27924Orientation.signs 8 0x92a5a295a574a7939273a753a543a592))).map Grid.toRows)
private def box27924_14_gram70_run32 : Option (Grid 12) := box27924_14_gram70_run32Rows.map Grid.ofRows
private theorem box27924_14_gram70_run32_eq : (box27924_14_gram70_run0.bind (run row27924Orientation.signs 8 0x92a5a295a574a7939273a753a543a592)) = box27924_14_gram70_run32 := by decide +kernel

private theorem box27924_14_gram70_run : box27924_14_gram68_right.bind (run row27924Orientation.signs 40 0x92a5a295a574a7939273a753a543a592a352a281321052a9a2b692a5a395a574a1749573b2739273b753ba43a791a28152712130b397a395b475a184b79397839573827391738173b753537143713271) = box27924_14_gram70_run32 :=
  run_from_eq row27924Orientation.signs 32 8 0x92a5a295a574a7939273a753a543a592a352a281321052a9a2b692a5a395a574a1749573b2739273b753ba43a791a28152712130b397a395b475a184b79397839573827391738173b753537143713271 box27924_14_gram70_run0_eq (box27924_14_gram70_run32_eq)

def box27924_14_gram70 : Tree 12 := .close 40 0x92a5a295a574a7939273a753a543a592a352a281321052a9a2b692a5a395a574a1749573b2739273b753ba43a791a28152712130b397a395b475a184b79397839573827391738173b753537143713271
private theorem box27924_14_gram70_checked : box27924_14_gram70.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram70_run (by decide +kernel)

def box27924_14_gram68 : Tree 12 := .split 8 0xa574a791a784a1848471917381735471 3 7 (93090673494605) box27924_14_gram69 box27924_14_gram70
private theorem box27924_14_gram68_checked : box27924_14_gram68.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram68_run box27924_14_gram68_left_eq box27924_14_gram68_right_eq box27924_14_gram69_checked box27924_14_gram70_checked

def box27924_14_gram64 : Tree 12 := .split 16 0x425143503210b397b753502121303210b39721303210b79397832173b7533271 1 7 (-81235828734905) box27924_14_gram65 box27924_14_gram68
private theorem box27924_14_gram64_checked : box27924_14_gram64.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram64_run box27924_14_gram64_left_eq box27924_14_gram64_right_eq box27924_14_gram65_checked box27924_14_gram68_checked

def box27924_14_gram56 : Tree 12 := .split 2 0x91755471 3 7 (83903200460906) box27924_14_gram57 box27924_14_gram64
theorem box27924_14_gram56_checked : box27924_14_gram56.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram56_run box27924_14_gram56_left_eq box27924_14_gram56_right_eq box27924_14_gram57_checked box27924_14_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
