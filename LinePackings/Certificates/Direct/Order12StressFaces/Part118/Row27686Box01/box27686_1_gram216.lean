module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram178_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351))).map Grid.toRows)
private def box27686_1_gram216_run0 : Option (Grid 12) := box27686_1_gram216_run0Rows.map Grid.ofRows
private theorem box27686_1_gram216_run0_eq : (box27686_1_gram178_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351)) = box27686_1_gram216_run0 := by decide +kernel

private theorem box27686_1_gram216_run : box27686_1_gram178_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351) = box27686_1_gram216_run0 :=
  box27686_1_gram216_run0_eq

private def box27686_1_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram216_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram216_left : Option (Grid 12) := box27686_1_gram216_leftRows.map Grid.ofRows
private theorem box27686_1_gram216_left_eq : splitChild? row27686Orientation.signs box27686_1_gram216_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram216_left := by decide +kernel

private def box27686_1_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram216_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram216_right : Option (Grid 12) := box27686_1_gram216_rightRows.map Grid.ofRows
private theorem box27686_1_gram216_right_eq : splitChild? row27686Orientation.signs box27686_1_gram216_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram216_right := by decide +kernel

private def box27686_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram216_left.bind (run row27686Orientation.signs 13 0x327070329541a9314031327092309143437175a371a3a3717031))).map Grid.toRows)
private def box27686_1_gram217_run0 : Option (Grid 12) := box27686_1_gram217_run0Rows.map Grid.ofRows
private theorem box27686_1_gram217_run0_eq : (box27686_1_gram216_left.bind (run row27686Orientation.signs 13 0x327070329541a9314031327092309143437175a371a3a3717031)) = box27686_1_gram217_run0 := by decide +kernel

private theorem box27686_1_gram217_run : box27686_1_gram216_left.bind (run row27686Orientation.signs 13 0x327070329541a9314031327092309143437175a371a3a3717031) = box27686_1_gram217_run0 :=
  box27686_1_gram217_run0_eq

private def box27686_1_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram217_run0 0 0 1 7 (-86994544380216) false).map Grid.toRows)
private def box27686_1_gram217_left : Option (Grid 12) := box27686_1_gram217_leftRows.map Grid.ofRows
private theorem box27686_1_gram217_left_eq : splitChild? row27686Orientation.signs box27686_1_gram217_run0 0 0 1 7 (-86994544380216) false = box27686_1_gram217_left := by decide +kernel

private def box27686_1_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram217_run0 0 0 1 7 (-86994544380216) true).map Grid.toRows)
private def box27686_1_gram217_right : Option (Grid 12) := box27686_1_gram217_rightRows.map Grid.ofRows
private theorem box27686_1_gram217_right_eq : splitChild? row27686Orientation.signs box27686_1_gram217_run0 0 0 1 7 (-86994544380216) true = box27686_1_gram217_right := by decide +kernel

private def box27686_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram217_left.bind (run row27686Orientation.signs 26 0xb78380912130b3988793a973987391732173973132709740a073a971987170314031974087a39143a37153714371974173417031))).map Grid.toRows)
private def box27686_1_gram218_run0 : Option (Grid 12) := box27686_1_gram218_run0Rows.map Grid.ofRows
private theorem box27686_1_gram218_run0_eq : (box27686_1_gram217_left.bind (run row27686Orientation.signs 26 0xb78380912130b3988793a973987391732173973132709740a073a971987170314031974087a39143a37153714371974173417031)) = box27686_1_gram218_run0 := by decide +kernel

private theorem box27686_1_gram218_run : box27686_1_gram217_left.bind (run row27686Orientation.signs 26 0xb78380912130b3988793a973987391732173973132709740a073a971987170314031974087a39143a37153714371974173417031) = box27686_1_gram218_run0 :=
  box27686_1_gram218_run0_eq

private def box27686_1_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram218_run0 0 0 1 10 (173712939324533) false).map Grid.toRows)
private def box27686_1_gram218_left : Option (Grid 12) := box27686_1_gram218_leftRows.map Grid.ofRows
private theorem box27686_1_gram218_left_eq : splitChild? row27686Orientation.signs box27686_1_gram218_run0 0 0 1 10 (173712939324533) false = box27686_1_gram218_left := by decide +kernel

private def box27686_1_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram218_run0 0 0 1 10 (173712939324533) true).map Grid.toRows)
private def box27686_1_gram218_right : Option (Grid 12) := box27686_1_gram218_rightRows.map Grid.ofRows
private theorem box27686_1_gram218_right_eq : splitChild? row27686Orientation.signs box27686_1_gram218_run0 0 0 1 10 (173712939324533) true = box27686_1_gram218_right := by decide +kernel

private def box27686_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram218_left.bind (run row27686Orientation.signs 32 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173ba3221303210b2659083b573a2735273217321303210b794217380919731914021303210908321732130321080a32173a04121303210217375a1a47121303210))).map Grid.toRows)
private def box27686_1_gram219_run0 : Option (Grid 12) := box27686_1_gram219_run0Rows.map Grid.ofRows
private theorem box27686_1_gram219_run0_eq : (box27686_1_gram218_left.bind (run row27686Orientation.signs 32 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173ba3221303210b2659083b573a2735273217321303210b794217380919731914021303210908321732130321080a32173a04121303210217375a1a47121303210)) = box27686_1_gram219_run0 := by decide +kernel

private def box27686_1_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram219_run0.bind (run row27686Orientation.signs 32 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173))).map Grid.toRows)
private def box27686_1_gram219_run32 : Option (Grid 12) := box27686_1_gram219_run32Rows.map Grid.ofRows
private theorem box27686_1_gram219_run32_eq : (box27686_1_gram219_run0.bind (run row27686Orientation.signs 32 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173)) = box27686_1_gram219_run32 := by decide +kernel

private def box27686_1_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram219_run32.bind (run row27686Orientation.signs 16 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a3))).map Grid.toRows)
private def box27686_1_gram219_run64 : Option (Grid 12) := box27686_1_gram219_run64Rows.map Grid.ofRows
private theorem box27686_1_gram219_run64_eq : (box27686_1_gram219_run32.bind (run row27686Orientation.signs 16 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a3)) = box27686_1_gram219_run64 := by decide +kernel

private theorem box27686_1_gram219_run : box27686_1_gram218_left.bind (run row27686Orientation.signs 80 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173ba3221303210b2659083b573a2735273217321303210b794217380919731914021303210908321732130321080a32173a04121303210217375a1a47121303210) = box27686_1_gram219_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173ba3221303210b2659083b573a2735273217321303210b794217380919731914021303210908321732130321080a32173a04121303210217375a1a47121303210 box27686_1_gram219_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173 box27686_1_gram219_run32_eq (box27686_1_gram219_run64_eq))

private def box27686_1_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram219_run64 0 0 1 7 (-98072867878835) false).map Grid.toRows)
private def box27686_1_gram219_left : Option (Grid 12) := box27686_1_gram219_leftRows.map Grid.ofRows
private theorem box27686_1_gram219_left_eq : splitChild? row27686Orientation.signs box27686_1_gram219_run64 0 0 1 7 (-98072867878835) false = box27686_1_gram219_left := by decide +kernel

private def box27686_1_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram219_run64 0 0 1 7 (-98072867878835) true).map Grid.toRows)
private def box27686_1_gram219_right : Option (Grid 12) := box27686_1_gram219_rightRows.map Grid.ofRows
private theorem box27686_1_gram219_right_eq : splitChild? row27686Orientation.signs box27686_1_gram219_run64 0 0 1 7 (-98072867878835) true = box27686_1_gram219_right := by decide +kernel

private def box27686_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram219_left.bind (run row27686Orientation.signs 25 0xb253b3a2b562ba3253713270b2a8b39852b6b26575a39873b573a27382735273b792ba3275a1a37153717341703192a03210))).map Grid.toRows)
private def box27686_1_gram220_run0 : Option (Grid 12) := box27686_1_gram220_run0Rows.map Grid.ofRows
private theorem box27686_1_gram220_run0_eq : (box27686_1_gram219_left.bind (run row27686Orientation.signs 25 0xb253b3a2b562ba3253713270b2a8b39852b6b26575a39873b573a27382735273b792ba3275a1a37153717341703192a03210)) = box27686_1_gram220_run0 := by decide +kernel

private theorem box27686_1_gram220_run : box27686_1_gram219_left.bind (run row27686Orientation.signs 25 0xb253b3a2b562ba3253713270b2a8b39852b6b26575a39873b573a27382735273b792ba3275a1a37153717341703192a03210) = box27686_1_gram220_run0 :=
  box27686_1_gram220_run0_eq

def box27686_1_gram220 : Tree 12 := .close 25 0xb253b3a2b562ba3253713270b2a8b39852b6b26575a39873b573a27382735273b792ba3275a1a37153717341703192a03210
private theorem box27686_1_gram220_checked : box27686_1_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram220_run (by decide +kernel)

private def box27686_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram219_right.bind (run row27686Orientation.signs 11 0x85b995b89873b57395738573b79275a1857153717341))).map Grid.toRows)
private def box27686_1_gram221_run0 : Option (Grid 12) := box27686_1_gram221_run0Rows.map Grid.ofRows
private theorem box27686_1_gram221_run0_eq : (box27686_1_gram219_right.bind (run row27686Orientation.signs 11 0x85b995b89873b57395738573b79275a1857153717341)) = box27686_1_gram221_run0 := by decide +kernel

private theorem box27686_1_gram221_run : box27686_1_gram219_right.bind (run row27686Orientation.signs 11 0x85b995b89873b57395738573b79275a1857153717341) = box27686_1_gram221_run0 :=
  box27686_1_gram221_run0_eq

def box27686_1_gram221 : Tree 12 := .close 11 0x85b995b89873b57395738573b79275a1857153717341
private theorem box27686_1_gram221_checked : box27686_1_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram221_run (by decide +kernel)

def box27686_1_gram219 : Tree 12 := .split 80 0xb7a852b6b26597a392a390a3b573a27352732173b79292a021303210a9b897a392a32173ba3221303210a9b8b26552732173ba322130321052b6b265b573a2735273217321303210b7a82173ba3221303210b265b573217321303210b7a82173ba3221303210b2659083b573a2735273217321303210b794217380919731914021303210908321732130321080a32173a04121303210217375a1a47121303210 1 7 (-98072867878835) box27686_1_gram220 box27686_1_gram221
private theorem box27686_1_gram219_checked : box27686_1_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram218_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram219_run box27686_1_gram219_left_eq box27686_1_gram219_right_eq box27686_1_gram220_checked box27686_1_gram221_checked

private def box27686_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram218_right.bind (run row27686Orientation.signs 16 0x52b6b2a352a3b573a27375a1a3715371734132a0b7a871a3a273a173a371a031))).map Grid.toRows)
private def box27686_1_gram222_run0 : Option (Grid 12) := box27686_1_gram222_run0Rows.map Grid.ofRows
private theorem box27686_1_gram222_run0_eq : (box27686_1_gram218_right.bind (run row27686Orientation.signs 16 0x52b6b2a352a3b573a27375a1a3715371734132a0b7a871a3a273a173a371a031)) = box27686_1_gram222_run0 := by decide +kernel

private theorem box27686_1_gram222_run : box27686_1_gram218_right.bind (run row27686Orientation.signs 16 0x52b6b2a352a3b573a27375a1a3715371734132a0b7a871a3a273a173a371a031) = box27686_1_gram222_run0 :=
  box27686_1_gram222_run0_eq

def box27686_1_gram222 : Tree 12 := .close 16 0x52b6b2a352a3b573a27375a1a3715371734132a0b7a871a3a273a173a371a031
private theorem box27686_1_gram222_checked : box27686_1_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram222_run (by decide +kernel)

def box27686_1_gram218 : Tree 12 := .split 26 0xb78380912130b3988793a973987391732173973132709740a073a971987170314031974087a39143a37153714371974173417031 1 10 (173712939324533) box27686_1_gram219 box27686_1_gram222
private theorem box27686_1_gram218_checked : box27686_1_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram218_run box27686_1_gram218_left_eq box27686_1_gram218_right_eq box27686_1_gram219_checked box27686_1_gram222_checked

private def box27686_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram217_right.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a35273217360527032a4719741a931a0315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_1_gram223_run0 : Option (Grid 12) := box27686_1_gram223_run0Rows.map Grid.ofRows
private theorem box27686_1_gram223_run0_eq : (box27686_1_gram217_right.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a35273217360527032a4719741a931a0315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031)) = box27686_1_gram223_run0 := by decide +kernel

private def box27686_1_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram223_run0.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320))).map Grid.toRows)
private def box27686_1_gram223_run32 : Option (Grid 12) := box27686_1_gram223_run32Rows.map Grid.ofRows
private theorem box27686_1_gram223_run32_eq : (box27686_1_gram223_run0.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320)) = box27686_1_gram223_run32 := by decide +kernel

private def box27686_1_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram223_run32.bind (run row27686Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27686_1_gram223_run64 : Option (Grid 12) := box27686_1_gram223_run64Rows.map Grid.ofRows
private theorem box27686_1_gram223_run64_eq : (box27686_1_gram223_run32.bind (run row27686Orientation.signs 1 0x9265)) = box27686_1_gram223_run64 := by decide +kernel

private theorem box27686_1_gram223_run : box27686_1_gram217_right.bind (run row27686Orientation.signs 65 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a35273217360527032a4719741a931a0315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031) = box27686_1_gram223_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a35273217360527032a4719741a931a0315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031 box27686_1_gram223_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320 box27686_1_gram223_run32_eq (box27686_1_gram223_run64_eq))

def box27686_1_gram223 : Tree 12 := .close 65 0x926592a3a97396739573a27376929562635276329731962163219740914021309610321061a592a3a973a273527391732173a653635260527032a940974021306320321090a35273217360527032a4719741a931a0315031403132a0914021303210a67575a352a350a3a983a2735273a1732173a0739143a3715371437173417031
private theorem box27686_1_gram223_checked : box27686_1_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram223_run (by decide +kernel)

def box27686_1_gram217 : Tree 12 := .split 13 0x327070329541a9314031327092309143437175a371a3a3717031 1 7 (-86994544380216) box27686_1_gram218 box27686_1_gram223
private theorem box27686_1_gram217_checked : box27686_1_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram217_run box27686_1_gram217_left_eq box27686_1_gram217_right_eq box27686_1_gram218_checked box27686_1_gram223_checked

private def box27686_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram216_right.bind (run row27686Orientation.signs 5 0x9541923075a391434371))).map Grid.toRows)
private def box27686_1_gram224_run0 : Option (Grid 12) := box27686_1_gram224_run0Rows.map Grid.ofRows
private theorem box27686_1_gram224_run0_eq : (box27686_1_gram216_right.bind (run row27686Orientation.signs 5 0x9541923075a391434371)) = box27686_1_gram224_run0 := by decide +kernel

private theorem box27686_1_gram224_run : box27686_1_gram216_right.bind (run row27686Orientation.signs 5 0x9541923075a391434371) = box27686_1_gram224_run0 :=
  box27686_1_gram224_run0_eq

private def box27686_1_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram224_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram224_left : Option (Grid 12) := box27686_1_gram224_leftRows.map Grid.ofRows
private theorem box27686_1_gram224_left_eq : splitChild? row27686Orientation.signs box27686_1_gram224_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram224_left := by decide +kernel

private def box27686_1_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram224_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram224_right : Option (Grid 12) := box27686_1_gram224_rightRows.map Grid.ofRows
private theorem box27686_1_gram224_right_eq : splitChild? row27686Orientation.signs box27686_1_gram224_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram224_right := by decide +kernel

private def box27686_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram224_left.bind (run row27686Orientation.signs 4 0x9831403191434371))).map Grid.toRows)
private def box27686_1_gram225_run0 : Option (Grid 12) := box27686_1_gram225_run0Rows.map Grid.ofRows
private theorem box27686_1_gram225_run0_eq : (box27686_1_gram224_left.bind (run row27686Orientation.signs 4 0x9831403191434371)) = box27686_1_gram225_run0 := by decide +kernel

private theorem box27686_1_gram225_run : box27686_1_gram224_left.bind (run row27686Orientation.signs 4 0x9831403191434371) = box27686_1_gram225_run0 :=
  box27686_1_gram225_run0_eq

private def box27686_1_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram225_run0 0 0 1 10 (178001374581401) false).map Grid.toRows)
private def box27686_1_gram225_left : Option (Grid 12) := box27686_1_gram225_leftRows.map Grid.ofRows
private theorem box27686_1_gram225_left_eq : splitChild? row27686Orientation.signs box27686_1_gram225_run0 0 0 1 10 (178001374581401) false = box27686_1_gram225_left := by decide +kernel

private def box27686_1_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram225_run0 0 0 1 10 (178001374581401) true).map Grid.toRows)
private def box27686_1_gram225_right : Option (Grid 12) := box27686_1_gram225_rightRows.map Grid.ofRows
private theorem box27686_1_gram225_right_eq : splitChild? row27686Orientation.signs box27686_1_gram225_run0 0 0 1 10 (178001374581401) true = box27686_1_gram225_right := by decide +kernel

private def box27686_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram225_left.bind (run row27686Orientation.signs 3 0xa34187a1a471))).map Grid.toRows)
private def box27686_1_gram226_run0 : Option (Grid 12) := box27686_1_gram226_run0Rows.map Grid.ofRows
private theorem box27686_1_gram226_run0_eq : (box27686_1_gram225_left.bind (run row27686Orientation.signs 3 0xa34187a1a471)) = box27686_1_gram226_run0 := by decide +kernel

private theorem box27686_1_gram226_run : box27686_1_gram225_left.bind (run row27686Orientation.signs 3 0xa34187a1a471) = box27686_1_gram226_run0 :=
  box27686_1_gram226_run0_eq

private def box27686_1_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram226_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram226_left : Option (Grid 12) := box27686_1_gram226_leftRows.map Grid.ofRows
private theorem box27686_1_gram226_left_eq : splitChild? row27686Orientation.signs box27686_1_gram226_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram226_left := by decide +kernel

private def box27686_1_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram226_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram226_right : Option (Grid 12) := box27686_1_gram226_rightRows.map Grid.ofRows
private theorem box27686_1_gram226_right_eq : splitChild? row27686Orientation.signs box27686_1_gram226_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram226_right := by decide +kernel

private def box27686_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram226_left.bind (run row27686Orientation.signs 10 0x9783984080a38493809184719741a04184a787a3))).map Grid.toRows)
private def box27686_1_gram227_run0 : Option (Grid 12) := box27686_1_gram227_run0Rows.map Grid.ofRows
private theorem box27686_1_gram227_run0_eq : (box27686_1_gram226_left.bind (run row27686Orientation.signs 10 0x9783984080a38493809184719741a04184a787a3)) = box27686_1_gram227_run0 := by decide +kernel

private theorem box27686_1_gram227_run : box27686_1_gram226_left.bind (run row27686Orientation.signs 10 0x9783984080a38493809184719741a04184a787a3) = box27686_1_gram227_run0 :=
  box27686_1_gram227_run0_eq

private def box27686_1_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram227_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram227_left : Option (Grid 12) := box27686_1_gram227_leftRows.map Grid.ofRows
private theorem box27686_1_gram227_left_eq : splitChild? row27686Orientation.signs box27686_1_gram227_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram227_left := by decide +kernel

private def box27686_1_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram227_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram227_right : Option (Grid 12) := box27686_1_gram227_rightRows.map Grid.ofRows
private theorem box27686_1_gram227_right_eq : splitChild? row27686Orientation.signs box27686_1_gram227_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram227_right := by decide +kernel

private def box27686_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram227_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b79475a3b7839873a27332709740a3717031))).map Grid.toRows)
private def box27686_1_gram228_run0 : Option (Grid 12) := box27686_1_gram228_run0Rows.map Grid.ofRows
private theorem box27686_1_gram228_run0_eq : (box27686_1_gram227_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b79475a3b7839873a27332709740a3717031)) = box27686_1_gram228_run0 := by decide +kernel

private theorem box27686_1_gram228_run : box27686_1_gram227_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b5735273b398b79475a3b7839873a27332709740a3717031) = box27686_1_gram228_run0 :=
  box27686_1_gram228_run0_eq

def box27686_1_gram228 : Tree 12 := .close 14 0x52b6b2a3b5735273b398b79475a3b7839873a27332709740a3717031
private theorem box27686_1_gram228_checked : box27686_1_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram228_run (by decide +kernel)

private def box27686_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram227_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b78398733270974087a375a3a37153717031))).map Grid.toRows)
private def box27686_1_gram229_run0 : Option (Grid 12) := box27686_1_gram229_run0Rows.map Grid.ofRows
private theorem box27686_1_gram229_run0_eq : (box27686_1_gram227_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b78398733270974087a375a3a37153717031)) = box27686_1_gram229_run0 := by decide +kernel

private theorem box27686_1_gram229_run : box27686_1_gram227_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b78398733270974087a375a3a37153717031) = box27686_1_gram229_run0 :=
  box27686_1_gram229_run0_eq

def box27686_1_gram229 : Tree 12 := .close 16 0x52b6b2a3b573a2735273b398b794b78398733270974087a375a3a37153717031
private theorem box27686_1_gram229_checked : box27686_1_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram229_run (by decide +kernel)

def box27686_1_gram227 : Tree 12 := .split 10 0x9783984080a38493809184719741a04184a787a3 1 7 (-97275425418955) box27686_1_gram228 box27686_1_gram229
private theorem box27686_1_gram227_checked : box27686_1_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram227_run box27686_1_gram227_left_eq box27686_1_gram227_right_eq box27686_1_gram228_checked box27686_1_gram229_checked

private def box27686_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram226_right.bind (run row27686Orientation.signs 3 0x84a787a375a3))).map Grid.toRows)
private def box27686_1_gram230_run0 : Option (Grid 12) := box27686_1_gram230_run0Rows.map Grid.ofRows
private theorem box27686_1_gram230_run0_eq : (box27686_1_gram226_right.bind (run row27686Orientation.signs 3 0x84a787a375a3)) = box27686_1_gram230_run0 := by decide +kernel

private theorem box27686_1_gram230_run : box27686_1_gram226_right.bind (run row27686Orientation.signs 3 0x84a787a375a3) = box27686_1_gram230_run0 :=
  box27686_1_gram230_run0_eq

private def box27686_1_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram230_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram230_left : Option (Grid 12) := box27686_1_gram230_leftRows.map Grid.ofRows
private theorem box27686_1_gram230_left_eq : splitChild? row27686Orientation.signs box27686_1_gram230_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram230_left := by decide +kernel

private def box27686_1_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram230_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram230_right : Option (Grid 12) := box27686_1_gram230_rightRows.map Grid.ofRows
private theorem box27686_1_gram230_right_eq : splitChild? row27686Orientation.signs box27686_1_gram230_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram230_right := by decide +kernel

private def box27686_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram230_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b781b398b7948793b19397839873a27352739173327098409740981087a375a380738471a37197417031))).map Grid.toRows)
private def box27686_1_gram231_run0 : Option (Grid 12) := box27686_1_gram231_run0Rows.map Grid.ofRows
private theorem box27686_1_gram231_run0_eq : (box27686_1_gram230_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b781b398b7948793b19397839873a27352739173327098409740981087a375a380738471a37197417031)) = box27686_1_gram231_run0 := by decide +kernel

private theorem box27686_1_gram231_run : box27686_1_gram230_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573b781b398b7948793b19397839873a27352739173327098409740981087a375a380738471a37197417031) = box27686_1_gram231_run0 :=
  box27686_1_gram231_run0_eq

def box27686_1_gram231 : Tree 12 := .close 24 0x52b6b2a3b573b781b398b7948793b19397839873a27352739173327098409740981087a375a380738471a37197417031
private theorem box27686_1_gram231_checked : box27686_1_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram231_run (by decide +kernel)

private def box27686_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram230_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a0518041503132a0879384939783a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a37163715371437197417031))).map Grid.toRows)
private def box27686_1_gram232_run0 : Option (Grid 12) := box27686_1_gram232_run0Rows.map Grid.ofRows
private theorem box27686_1_gram232_run0_eq : (box27686_1_gram230_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a0518041503132a0879384939783a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a37163715371437197417031)) = box27686_1_gram232_run0 := by decide +kernel

private def box27686_1_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram232_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a051))).map Grid.toRows)
private def box27686_1_gram232_run32 : Option (Grid 12) := box27686_1_gram232_run32Rows.map Grid.ofRows
private theorem box27686_1_gram232_run32_eq : (box27686_1_gram232_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a051)) = box27686_1_gram232_run32 := by decide +kernel

private def box27686_1_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram232_run32.bind (run row27686Orientation.signs 2 0x76a3a693))).map Grid.toRows)
private def box27686_1_gram232_run64 : Option (Grid 12) := box27686_1_gram232_run64Rows.map Grid.ofRows
private theorem box27686_1_gram232_run64_eq : (box27686_1_gram232_run32.bind (run row27686Orientation.signs 2 0x76a3a693)) = box27686_1_gram232_run64 := by decide +kernel

private theorem box27686_1_gram232_run : box27686_1_gram230_right.bind (run row27686Orientation.signs 66 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a0518041503132a0879384939783a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a37163715371437197417031) = box27686_1_gram232_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a0518041503132a0879384939783a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a37163715371437197417031 box27686_1_gram232_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a051 box27686_1_gram232_run32_eq (box27686_1_gram232_run64_eq))

def box27686_1_gram232 : Tree 12 := .close 66 0x76a3a6937693967376929672637297627691967196b861a592a39873a2739173a621862192a032a0a9409740914061a590839873a273827381732173a65376a26352a0518041503132a0879384939783a273527363725371a0514031327098409740a67587a375a38493a983a0738073507375a1a4718471a37163715371437197417031
private theorem box27686_1_gram232_checked : box27686_1_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram232_run (by decide +kernel)

def box27686_1_gram230 : Tree 12 := .split 3 0x84a787a375a3 1 7 (-97275425418955) box27686_1_gram231 box27686_1_gram232
private theorem box27686_1_gram230_checked : box27686_1_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram230_run box27686_1_gram230_left_eq box27686_1_gram230_right_eq box27686_1_gram231_checked box27686_1_gram232_checked

def box27686_1_gram226 : Tree 12 := .split 3 0xa34187a1a471 3 7 (-2282539519435) box27686_1_gram227 box27686_1_gram230
private theorem box27686_1_gram226_checked : box27686_1_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram226_run box27686_1_gram226_left_eq box27686_1_gram226_right_eq box27686_1_gram227_checked box27686_1_gram230_checked

private def box27686_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram225_right.bind (run row27686Orientation.signs 32 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a07387a173a1a471a341a031703140313270984081a371a380a38493a173807387a1a4718471a3714371a0317031981084a787a381a371a380a3a371a451a431a031))).map Grid.toRows)
private def box27686_1_gram233_run0 : Option (Grid 12) := box27686_1_gram233_run0Rows.map Grid.ofRows
private theorem box27686_1_gram233_run0_eq : (box27686_1_gram225_right.bind (run row27686Orientation.signs 32 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a07387a173a1a471a341a031703140313270984081a371a380a38493a173807387a1a4718471a3714371a0317031981084a787a381a371a380a3a371a451a431a031)) = box27686_1_gram233_run0 := by decide +kernel

private def box27686_1_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram233_run0.bind (run row27686Orientation.signs 32 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a073))).map Grid.toRows)
private def box27686_1_gram233_run32 : Option (Grid 12) := box27686_1_gram233_run32Rows.map Grid.ofRows
private theorem box27686_1_gram233_run32_eq : (box27686_1_gram233_run0.bind (run row27686Orientation.signs 32 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a073)) = box27686_1_gram233_run32 := by decide +kernel

private def box27686_1_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram233_run32.bind (run row27686Orientation.signs 2 0x52b6b584))).map Grid.toRows)
private def box27686_1_gram233_run64 : Option (Grid 12) := box27686_1_gram233_run64Rows.map Grid.ofRows
private theorem box27686_1_gram233_run64_eq : (box27686_1_gram233_run32.bind (run row27686Orientation.signs 2 0x52b6b584)) = box27686_1_gram233_run64 := by decide +kernel

private theorem box27686_1_gram233_run : box27686_1_gram225_right.bind (run row27686Orientation.signs 66 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a07387a173a1a471a341a031703140313270984081a371a380a38493a173807387a1a4718471a3714371a0317031981084a787a381a371a380a3a371a451a431a031) = box27686_1_gram233_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a07387a173a1a471a341a031703140313270984081a371a380a38493a173807387a1a4718471a3714371a0317031981084a787a381a371a380a3a371a451a431a031 box27686_1_gram233_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a073 box27686_1_gram233_run32_eq (box27686_1_gram233_run64_eq))

def box27686_1_gram233 : Tree 12 := .close 66 0x52b6b584b2a3ba93b4938493ba83a983b5738573a273527387a185a173a18471547153714371a34132a0a940b398b375b79497a387a375a381a3a983b783a273a173a07387a173a1a471a341a031703140313270984081a371a380a38493a173807387a1a4718471a3714371a0317031981084a787a381a371a380a3a371a451a431a031
private theorem box27686_1_gram233_checked : box27686_1_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram225_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram233_run (by decide +kernel)

def box27686_1_gram225 : Tree 12 := .split 4 0x9831403191434371 1 10 (178001374581401) box27686_1_gram226 box27686_1_gram233
private theorem box27686_1_gram225_checked : box27686_1_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram225_run box27686_1_gram225_left_eq box27686_1_gram225_right_eq box27686_1_gram226_checked box27686_1_gram233_checked

private def box27686_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram224_right.bind (run row27686Orientation.signs 32 0x61a5a675a2732173a6536352763270322130321052732173321021732130321021736352213032108493527321739840213063203210849321736052974150419731984091402130321080a3849352732173807387a1a471547198318431a03150314031327075a3a173a953954391435471a371537143717031))).map Grid.toRows)
private def box27686_1_gram234_run0 : Option (Grid 12) := box27686_1_gram234_run0Rows.map Grid.ofRows
private theorem box27686_1_gram234_run0_eq : (box27686_1_gram224_right.bind (run row27686Orientation.signs 32 0x61a5a675a2732173a6536352763270322130321052732173321021732130321021736352213032108493527321739840213063203210849321736052974150419731984091402130321080a3849352732173807387a1a471547198318431a03150314031327075a3a173a953954391435471a371537143717031)) = box27686_1_gram234_run0 := by decide +kernel

private def box27686_1_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram234_run0.bind (run row27686Orientation.signs 29 0x61a5a675a2732173a653635276327032213032105273217332102173213032102173635221303210849352732173984021306320321084932173))).map Grid.toRows)
private def box27686_1_gram234_run32 : Option (Grid 12) := box27686_1_gram234_run32Rows.map Grid.ofRows
private theorem box27686_1_gram234_run32_eq : (box27686_1_gram234_run0.bind (run row27686Orientation.signs 29 0x61a5a675a2732173a653635276327032213032105273217332102173213032102173635221303210849352732173984021306320321084932173)) = box27686_1_gram234_run32 := by decide +kernel

private theorem box27686_1_gram234_run : box27686_1_gram224_right.bind (run row27686Orientation.signs 61 0x61a5a675a2732173a6536352763270322130321052732173321021732130321021736352213032108493527321739840213063203210849321736052974150419731984091402130321080a3849352732173807387a1a471547198318431a03150314031327075a3a173a953954391435471a371537143717031) = box27686_1_gram234_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x61a5a675a2732173a6536352763270322130321052732173321021732130321021736352213032108493527321739840213063203210849321736052974150419731984091402130321080a3849352732173807387a1a471547198318431a03150314031327075a3a173a953954391435471a371537143717031 box27686_1_gram234_run0_eq (box27686_1_gram234_run32_eq)

private def box27686_1_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram234_run32 0 0 1 10 (171902295590816) false).map Grid.toRows)
private def box27686_1_gram234_left : Option (Grid 12) := box27686_1_gram234_leftRows.map Grid.ofRows
private theorem box27686_1_gram234_left_eq : splitChild? row27686Orientation.signs box27686_1_gram234_run32 0 0 1 10 (171902295590816) false = box27686_1_gram234_left := by decide +kernel

private def box27686_1_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram234_run32 0 0 1 10 (171902295590816) true).map Grid.toRows)
private def box27686_1_gram234_right : Option (Grid 12) := box27686_1_gram234_rightRows.map Grid.ofRows
private theorem box27686_1_gram234_right_eq : splitChild? row27686Orientation.signs box27686_1_gram234_run32 0 0 1 10 (171902295590816) true = box27686_1_gram234_right := by decide +kernel

private def box27686_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram234_left.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a38493a2735273217376a284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a27321738073763287a1a471a051a341a031a62121303210))).map Grid.toRows)
private def box27686_1_gram235_run0 : Option (Grid 12) := box27686_1_gram235_run0Rows.map Grid.ofRows
private theorem box27686_1_gram235_run0_eq : (box27686_1_gram234_left.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a38493a2735273217376a284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a27321738073763287a1a471a051a341a031a62121303210)) = box27686_1_gram235_run0 := by decide +kernel

private def box27686_1_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram235_run0.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a3))).map Grid.toRows)
private def box27686_1_gram235_run32 : Option (Grid 12) := box27686_1_gram235_run32Rows.map Grid.ofRows
private theorem box27686_1_gram235_run32_eq : (box27686_1_gram235_run0.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a3)) = box27686_1_gram235_run32 := by decide +kernel

private def box27686_1_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram235_run32.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610))).map Grid.toRows)
private def box27686_1_gram235_run64 : Option (Grid 12) := box27686_1_gram235_run64Rows.map Grid.ofRows
private theorem box27686_1_gram235_run64_eq : (box27686_1_gram235_run32.bind (run row27686Orientation.signs 32 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610)) = box27686_1_gram235_run64 := by decide +kernel

private def box27686_1_gram235_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram235_run64.bind (run row27686Orientation.signs 26 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a62186219840))).map Grid.toRows)
private def box27686_1_gram235_run96 : Option (Grid 12) := box27686_1_gram235_run96Rows.map Grid.ofRows
private theorem box27686_1_gram235_run96_eq : (box27686_1_gram235_run64.bind (run row27686Orientation.signs 26 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a62186219840)) = box27686_1_gram235_run96 := by decide +kernel

private theorem box27686_1_gram235_run : box27686_1_gram234_left.bind (run row27686Orientation.signs 122 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a38493a2735273217376a284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a27321738073763287a1a471a051a341a031a62121303210) = box27686_1_gram235_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a38493a2735273217376a284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a27321738073763287a1a471a051a341a031a62121303210 box27686_1_gram235_run0_eq (run_from_eq row27686Orientation.signs 32 58 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a3 box27686_1_gram235_run32_eq (run_from_eq row27686Orientation.signs 32 26 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610 box27686_1_gram235_run64_eq (box27686_1_gram235_run96_eq)))

def box27686_1_gram235 : Tree 12 := .close 122 0xa3656394a6939683a9536492a3829562869196816481986182616321a940961086b996b898b661a592a390a3a983a621862198409540961086b996b898b690a38493a273827382618621a940984021309610321086b961a590a3849360528261a6516451a05150414231a621a940984021309610321086b961a590a380a38493a2738273527321736372607260527632967184715471a651a0515041a031a62176216321a94098402130321061a587a375a380a38493a2735273217376a284715471a651a341a031a62198402130321084a761a5a67587a375a380a3a27321738073763287a1a471a051a341a031a62121303210
private theorem box27686_1_gram235_checked : box27686_1_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram235_run (by decide +kernel)

private def box27686_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram234_right.bind (run row27686Orientation.signs 32 0x9265957497a375a392a352a3a2735273a953956273a15471a371537196a092a0a940a67575a392a352a371a390a3a983a2735273a173a0736052763273a1a471a371a931a431a031a321))).map Grid.toRows)
private def box27686_1_gram236_run0 : Option (Grid 12) := box27686_1_gram236_run0Rows.map Grid.ofRows
private theorem box27686_1_gram236_run0_eq : (box27686_1_gram234_right.bind (run row27686Orientation.signs 32 0x9265957497a375a392a352a3a2735273a953956273a15471a371537196a092a0a940a67575a392a352a371a390a3a983a2735273a173a0736052763273a1a471a371a931a431a031a321)) = box27686_1_gram236_run0 := by decide +kernel

private def box27686_1_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram236_run0.bind (run row27686Orientation.signs 5 0x9265957497a375a392a3))).map Grid.toRows)
private def box27686_1_gram236_run32 : Option (Grid 12) := box27686_1_gram236_run32Rows.map Grid.ofRows
private theorem box27686_1_gram236_run32_eq : (box27686_1_gram236_run0.bind (run row27686Orientation.signs 5 0x9265957497a375a392a3)) = box27686_1_gram236_run32 := by decide +kernel

private theorem box27686_1_gram236_run : box27686_1_gram234_right.bind (run row27686Orientation.signs 37 0x9265957497a375a392a352a3a2735273a953956273a15471a371537196a092a0a940a67575a392a352a371a390a3a983a2735273a173a0736052763273a1a471a371a931a431a031a321) = box27686_1_gram236_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9265957497a375a392a352a3a2735273a953956273a15471a371537196a092a0a940a67575a392a352a371a390a3a983a2735273a173a0736052763273a1a471a371a931a431a031a321 box27686_1_gram236_run0_eq (box27686_1_gram236_run32_eq)

def box27686_1_gram236 : Tree 12 := .close 37 0x9265957497a375a392a352a3a2735273a953956273a15471a371537196a092a0a940a67575a392a352a371a390a3a983a2735273a173a0736052763273a1a471a371a931a431a031a321
private theorem box27686_1_gram236_checked : box27686_1_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram236_run (by decide +kernel)

def box27686_1_gram234 : Tree 12 := .split 61 0x61a5a675a2732173a6536352763270322130321052732173321021732130321021736352213032108493527321739840213063203210849321736052974150419731984091402130321080a3849352732173807387a1a471547198318431a03150314031327075a3a173a953954391435471a371537143717031 1 10 (171902295590816) box27686_1_gram235 box27686_1_gram236
private theorem box27686_1_gram234_checked : box27686_1_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram234_run box27686_1_gram234_left_eq box27686_1_gram234_right_eq box27686_1_gram235_checked box27686_1_gram236_checked

def box27686_1_gram224 : Tree 12 := .split 5 0x9541923075a391434371 1 7 (-85399659460456) box27686_1_gram225 box27686_1_gram234
private theorem box27686_1_gram224_checked : box27686_1_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram224_run box27686_1_gram224_left_eq box27686_1_gram224_right_eq box27686_1_gram225_checked box27686_1_gram234_checked

def box27686_1_gram216 : Tree 12 := .split 4 0x4375547175a3a351 3 7 (-14426060611487) box27686_1_gram217 box27686_1_gram224
theorem box27686_1_gram216_checked : box27686_1_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram216_run box27686_1_gram216_left_eq box27686_1_gram216_right_eq box27686_1_gram217_checked box27686_1_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
