module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07.Bounds

/-! # Gram checks for row 27924 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram17_right.bind (run row27924Orientation.signs 18 0x4375a784a184715484715471715454717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27924_7_gram49_run0 : Option (Grid 12) := box27924_7_gram49_run0Rows.map Grid.ofRows
private theorem box27924_7_gram49_run0_eq : (box27924_7_gram17_right.bind (run row27924Orientation.signs 18 0x4375a784a184715484715471715454717154547171545471715454717154547171545471)) = box27924_7_gram49_run0 := by decide +kernel

private theorem box27924_7_gram49_run : box27924_7_gram17_right.bind (run row27924Orientation.signs 18 0x4375a784a184715484715471715454717154547171545471715454717154547171545471) = box27924_7_gram49_run0 :=
  box27924_7_gram49_run0_eq

private def box27924_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram49_run0 0 0 3 7 (59749611115153) false).map Grid.toRows)
private def box27924_7_gram49_left : Option (Grid 12) := box27924_7_gram49_leftRows.map Grid.ofRows
private theorem box27924_7_gram49_left_eq : splitChild? row27924Orientation.signs box27924_7_gram49_run0 0 0 3 7 (59749611115153) false = box27924_7_gram49_left := by decide +kernel

private def box27924_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram49_run0 0 0 3 7 (59749611115153) true).map Grid.toRows)
private def box27924_7_gram49_right : Option (Grid 12) := box27924_7_gram49_rightRows.map Grid.ofRows
private theorem box27924_7_gram49_right_eq : splitChild? row27924Orientation.signs box27924_7_gram49_run0 0 0 3 7 (59749611115153) true = box27924_7_gram49_right := by decide +kernel

private def box27924_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram49_left.bind (run row27924Orientation.signs 32 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b27352739173ba53b753a253a053a352a781978184715471437150715341703132704375a265a784a184a574715491b39783b173b753a78184715471537143717031))).map Grid.toRows)
private def box27924_7_gram50_run0 : Option (Grid 12) := box27924_7_gram50_run0Rows.map Grid.ofRows
private theorem box27924_7_gram50_run0_eq : (box27924_7_gram49_left.bind (run row27924Orientation.signs 32 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b27352739173ba53b753a253a053a352a781978184715471437150715341703132704375a265a784a184a574715491b39783b173b753a78184715471537143717031)) = box27924_7_gram50_run0 := by decide +kernel

private def box27924_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram50_run0.bind (run row27924Orientation.signs 32 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b273))).map Grid.toRows)
private def box27924_7_gram50_run32 : Option (Grid 12) := box27924_7_gram50_run32Rows.map Grid.ofRows
private theorem box27924_7_gram50_run32_eq : (box27924_7_gram50_run0.bind (run row27924Orientation.signs 32 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b273)) = box27924_7_gram50_run32 := by decide +kernel

private def box27924_7_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram50_run32.bind (run row27924Orientation.signs 27 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791))).map Grid.toRows)
private def box27924_7_gram50_run64 : Option (Grid 12) := box27924_7_gram50_run64Rows.map Grid.ofRows
private theorem box27924_7_gram50_run64_eq : (box27924_7_gram50_run32.bind (run row27924Orientation.signs 27 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791)) = box27924_7_gram50_run64 := by decide +kernel

private theorem box27924_7_gram50_run : box27924_7_gram49_left.bind (run row27924Orientation.signs 91 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b27352739173ba53b753a253a053a352a781978184715471437150715341703132704375a265a784a184a574715491b39783b173b753a78184715471537143717031) = box27924_7_gram50_run64 :=
  run_from_eq row27924Orientation.signs 32 59 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b27352739173ba53b753a253a053a352a781978184715471437150715341703132704375a265a784a184a574715491b39783b173b753a78184715471537143717031 box27924_7_gram50_run0_eq (run_from_eq row27924Orientation.signs 32 27 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b273 box27924_7_gram50_run32_eq (box27924_7_gram50_run64_eq))

def box27924_7_gram50 : Tree 12 := .close 91 0x952195a092a052a0a2902190a5209120921021a9a2b692b6b2a696a590a4a574a174b273927352739173ba53b753a253a352a052a791a091978195719471a2503250b397a2b6a184a574b27352739173ba53b753a053a352a791a0919781847153415041403132709230a2b6a784a184a5747154b27352739173ba53b753a253a053a352a781978184715471437150715341703132704375a265a784a184a574715491b39783b173b753a78184715471537143717031
private theorem box27924_7_gram50_checked : box27924_7_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram50_run (by decide +kernel)

private def box27924_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram49_right.bind (run row27924Orientation.signs 32 0xa2b684715471827142717031ba84a57471549283b873827381732173b753b453b253a7818471547153413270b897b475715497838173b7535471537143717031))).map Grid.toRows)
private def box27924_7_gram51_run0 : Option (Grid 12) := box27924_7_gram51_run0Rows.map Grid.ofRows
private theorem box27924_7_gram51_run0_eq : (box27924_7_gram49_right.bind (run row27924Orientation.signs 32 0xa2b684715471827142717031ba84a57471549283b873827381732173b753b453b253a7818471547153413270b897b475715497838173b7535471537143717031)) = box27924_7_gram51_run0 := by decide +kernel

private theorem box27924_7_gram51_run : box27924_7_gram49_right.bind (run row27924Orientation.signs 32 0xa2b684715471827142717031ba84a57471549283b873827381732173b753b453b253a7818471547153413270b897b475715497838173b7535471537143717031) = box27924_7_gram51_run0 :=
  box27924_7_gram51_run0_eq

private def box27924_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram51_run0 0 0 3 7 (79051115936339) false).map Grid.toRows)
private def box27924_7_gram51_left : Option (Grid 12) := box27924_7_gram51_leftRows.map Grid.ofRows
private theorem box27924_7_gram51_left_eq : splitChild? row27924Orientation.signs box27924_7_gram51_run0 0 0 3 7 (79051115936339) false = box27924_7_gram51_left := by decide +kernel

private def box27924_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram51_run0 0 0 3 7 (79051115936339) true).map Grid.toRows)
private def box27924_7_gram51_right : Option (Grid 12) := box27924_7_gram51_rightRows.map Grid.ofRows
private theorem box27924_7_gram51_right_eq : splitChild? row27924Orientation.signs box27924_7_gram51_run0 0 0 3 7 (79051115936339) true = box27924_7_gram51_right := by decide +kernel

private def box27924_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram51_left.bind (run row27924Orientation.signs 32 0x92a1a2812190927021a8a2b692b6b2a696a5ba84a284a184a574a274a79397839083b8739573b2738273917381738073b753b4534253a3525371437170313270))).map Grid.toRows)
private def box27924_7_gram52_run0 : Option (Grid 12) := box27924_7_gram52_run0Rows.map Grid.ofRows
private theorem box27924_7_gram52_run0_eq : (box27924_7_gram51_left.bind (run row27924Orientation.signs 32 0x92a1a2812190927021a8a2b692b6b2a696a5ba84a284a184a574a274a79397839083b8739573b2738273917381738073b753b4534253a3525371437170313270)) = box27924_7_gram52_run0 := by decide +kernel

private theorem box27924_7_gram52_run : box27924_7_gram51_left.bind (run row27924Orientation.signs 32 0x92a1a2812190927021a8a2b692b6b2a696a5ba84a284a184a574a274a79397839083b8739573b2738273917381738073b753b4534253a3525371437170313270) = box27924_7_gram52_run0 :=
  box27924_7_gram52_run0_eq

def box27924_7_gram52 : Tree 12 := .close 32 0x92a1a2812190927021a8a2b692b6b2a696a5ba84a284a184a574a274a79397839083b8739573b2738273917381738073b753b4534253a3525371437170313270
private theorem box27924_7_gram52_checked : box27924_7_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram52_run (by decide +kernel)

private def box27924_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram51_right.bind (run row27924Orientation.signs 17 0xa8212180821021a8a2b6ba84a184b873827381738073b453b2535371437170313270))).map Grid.toRows)
private def box27924_7_gram53_run0 : Option (Grid 12) := box27924_7_gram53_run0Rows.map Grid.ofRows
private theorem box27924_7_gram53_run0_eq : (box27924_7_gram51_right.bind (run row27924Orientation.signs 17 0xa8212180821021a8a2b6ba84a184b873827381738073b453b2535371437170313270)) = box27924_7_gram53_run0 := by decide +kernel

private theorem box27924_7_gram53_run : box27924_7_gram51_right.bind (run row27924Orientation.signs 17 0xa8212180821021a8a2b6ba84a184b873827381738073b453b2535371437170313270) = box27924_7_gram53_run0 :=
  box27924_7_gram53_run0_eq

def box27924_7_gram53 : Tree 12 := .close 17 0xa8212180821021a8a2b6ba84a184b873827381738073b453b2535371437170313270
private theorem box27924_7_gram53_checked : box27924_7_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram53_run (by decide +kernel)

def box27924_7_gram51 : Tree 12 := .split 32 0xa2b684715471827142717031ba84a57471549283b873827381732173b753b453b253a7818471547153413270b897b475715497838173b7535471537143717031 3 7 (79051115936339) box27924_7_gram52 box27924_7_gram53
private theorem box27924_7_gram51_checked : box27924_7_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram51_run box27924_7_gram51_left_eq box27924_7_gram51_right_eq box27924_7_gram52_checked box27924_7_gram53_checked

def box27924_7_gram49 : Tree 12 := .split 18 0x4375a784a184715484715471715454717154547171545471715454717154547171545471 3 7 (59749611115153) box27924_7_gram50 box27924_7_gram51
theorem box27924_7_gram49_checked : box27924_7_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram49_run box27924_7_gram49_left_eq box27924_7_gram49_right_eq box27924_7_gram50_checked box27924_7_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
