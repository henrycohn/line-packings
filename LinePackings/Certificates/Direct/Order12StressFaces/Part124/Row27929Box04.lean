module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27929_4_start : Option (Grid 12) := box27929_4_startRows.map Grid.ofRows
private theorem box27929_4_start_eq : (some (angleStart row27929Pattern row27929Cuts (205635062673177, 206004498580110))) = box27929_4_start := by decide +kernel

private def box27929_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092))).map Grid.toRows)
private def box27929_4_gram0_run0 : Option (Grid 12) := box27929_4_gram0_run0Rows.map Grid.ofRows
private theorem box27929_4_gram0_run0_eq : (box27929_4_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092)) = box27929_4_gram0_run0 := by decide +kernel

private theorem box27929_4_gram0_run : box27929_4_start.bind (run row27929Orientation.signs 4 0xa1847563b6537092) = box27929_4_gram0_run0 :=
  box27929_4_gram0_run0_eq

private def box27929_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram0_run0 0 0 3 7 (114756288986714) false).map Grid.toRows)
private def box27929_4_gram0_left : Option (Grid 12) := box27929_4_gram0_leftRows.map Grid.ofRows
private theorem box27929_4_gram0_left_eq : splitChild? row27929Orientation.signs box27929_4_gram0_run0 0 0 3 7 (114756288986714) false = box27929_4_gram0_left := by decide +kernel

private def box27929_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram0_run0 0 0 3 7 (114756288986714) true).map Grid.toRows)
private def box27929_4_gram0_right : Option (Grid 12) := box27929_4_gram0_rightRows.map Grid.ofRows
private theorem box27929_4_gram0_right_eq : splitChild? row27929Orientation.signs box27929_4_gram0_run0 0 0 3 7 (114756288986714) true = box27929_4_gram0_right := by decide +kernel

private theorem box27929_4_gram1_run : box27929_4_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_4_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_4_gram0_left

private def box27929_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram0_left 0 0 0 7 (71078060679256) false).map Grid.toRows)
private def box27929_4_gram1_left : Option (Grid 12) := box27929_4_gram1_leftRows.map Grid.ofRows
private theorem box27929_4_gram1_left_eq : splitChild? row27929Orientation.signs box27929_4_gram0_left 0 0 0 7 (71078060679256) false = box27929_4_gram1_left := by decide +kernel

private def box27929_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram0_left 0 0 0 7 (71078060679256) true).map Grid.toRows)
private def box27929_4_gram1_right : Option (Grid 12) := box27929_4_gram1_rightRows.map Grid.ofRows
private theorem box27929_4_gram1_right_eq : splitChild? row27929Orientation.signs box27929_4_gram0_left 0 0 0 7 (71078060679256) true = box27929_4_gram1_right := by decide +kernel

private def box27929_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram1_left.bind (run row27929Orientation.signs 26 0x32102165617452b371307398769497407320321064a994a664a994a62130321064a994a62130321064a994a6213064a994703270))).map Grid.toRows)
private def box27929_4_gram2_run0 : Option (Grid 12) := box27929_4_gram2_run0Rows.map Grid.ofRows
private theorem box27929_4_gram2_run0_eq : (box27929_4_gram1_left.bind (run row27929Orientation.signs 26 0x32102165617452b371307398769497407320321064a994a664a994a62130321064a994a62130321064a994a6213064a994703270)) = box27929_4_gram2_run0 := by decide +kernel

private theorem box27929_4_gram2_run : box27929_4_gram1_left.bind (run row27929Orientation.signs 26 0x32102165617452b371307398769497407320321064a994a664a994a62130321064a994a62130321064a994a6213064a994703270) = box27929_4_gram2_run0 :=
  box27929_4_gram2_run0_eq

def box27929_4_gram2 : Tree 12 := .close 26 0x32102165617452b371307398769497407320321064a994a664a994a62130321064a994a62130321064a994a6213064a994703270
private theorem box27929_4_gram2_checked : box27929_4_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27929_4_gram2_run (by decide +kernel)

private theorem box27929_4_gram3_run : box27929_4_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_4_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_4_gram1_right

private def box27929_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram1_right 0 0 3 7 (69132184190016) false).map Grid.toRows)
private def box27929_4_gram3_left : Option (Grid 12) := box27929_4_gram3_leftRows.map Grid.ofRows
private theorem box27929_4_gram3_left_eq : splitChild? row27929Orientation.signs box27929_4_gram1_right 0 0 3 7 (69132184190016) false = box27929_4_gram3_left := by decide +kernel

private def box27929_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram1_right 0 0 3 7 (69132184190016) true).map Grid.toRows)
private def box27929_4_gram3_right : Option (Grid 12) := box27929_4_gram3_rightRows.map Grid.ofRows
private theorem box27929_4_gram3_right_eq : splitChild? row27929Orientation.signs box27929_4_gram1_right 0 0 3 7 (69132184190016) true = box27929_4_gram3_right := by decide +kernel

private def box27929_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram3_left.bind (run row27929Orientation.signs 5 0xa78576b354a885b775b3))).map Grid.toRows)
private def box27929_4_gram4_run0 : Option (Grid 12) := box27929_4_gram4_run0Rows.map Grid.ofRows
private theorem box27929_4_gram4_run0_eq : (box27929_4_gram3_left.bind (run row27929Orientation.signs 5 0xa78576b354a885b775b3)) = box27929_4_gram4_run0 := by decide +kernel

private theorem box27929_4_gram4_run : box27929_4_gram3_left.bind (run row27929Orientation.signs 5 0xa78576b354a885b775b3) = box27929_4_gram4_run0 :=
  box27929_4_gram4_run0_eq

private def box27929_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram4_run0 0 0 0 7 (96656302675466) false).map Grid.toRows)
private def box27929_4_gram4_left : Option (Grid 12) := box27929_4_gram4_leftRows.map Grid.ofRows
private theorem box27929_4_gram4_left_eq : splitChild? row27929Orientation.signs box27929_4_gram4_run0 0 0 0 7 (96656302675466) false = box27929_4_gram4_left := by decide +kernel

private def box27929_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram4_run0 0 0 0 7 (96656302675466) true).map Grid.toRows)
private def box27929_4_gram4_right : Option (Grid 12) := box27929_4_gram4_rightRows.map Grid.ofRows
private theorem box27929_4_gram4_right_eq : splitChild? row27929Orientation.signs box27929_4_gram4_run0 0 0 0 7 (96656302675466) true = box27929_4_gram4_right := by decide +kernel

private def box27929_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram4_left.bind (run row27929Orientation.signs 8 0x81a585a4a574a1745471a75175417130))).map Grid.toRows)
private def box27929_4_gram5_run0 : Option (Grid 12) := box27929_4_gram5_run0Rows.map Grid.ofRows
private theorem box27929_4_gram5_run0_eq : (box27929_4_gram4_left.bind (run row27929Orientation.signs 8 0x81a585a4a574a1745471a75175417130)) = box27929_4_gram5_run0 := by decide +kernel

private theorem box27929_4_gram5_run : box27929_4_gram4_left.bind (run row27929Orientation.signs 8 0x81a585a4a574a1745471a75175417130) = box27929_4_gram5_run0 :=
  box27929_4_gram5_run0_eq

def box27929_4_gram5 : Tree 12 := .close 8 0x81a585a4a574a1745471a75175417130
private theorem box27929_4_gram5_checked : box27929_4_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27929_4_gram5_run (by decide +kernel)

private def box27929_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram4_right.bind (run row27929Orientation.signs 4 0x7630607276323270))).map Grid.toRows)
private def box27929_4_gram6_run0 : Option (Grid 12) := box27929_4_gram6_run0Rows.map Grid.ofRows
private theorem box27929_4_gram6_run0_eq : (box27929_4_gram4_right.bind (run row27929Orientation.signs 4 0x7630607276323270)) = box27929_4_gram6_run0 := by decide +kernel

private theorem box27929_4_gram6_run : box27929_4_gram4_right.bind (run row27929Orientation.signs 4 0x7630607276323270) = box27929_4_gram6_run0 :=
  box27929_4_gram6_run0_eq

def box27929_4_gram6 : Tree 12 := .close 4 0x7630607276323270
private theorem box27929_4_gram6_checked : box27929_4_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27929_4_gram6_run (by decide +kernel)

def box27929_4_gram4 : Tree 12 := .split 5 0xa78576b354a885b775b3 0 7 (96656302675466) box27929_4_gram5 box27929_4_gram6
private theorem box27929_4_gram4_checked : box27929_4_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27929_4_gram4_run box27929_4_gram4_left_eq box27929_4_gram4_right_eq box27929_4_gram5_checked box27929_4_gram6_checked

private def box27929_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram3_right.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b38293827390738073ba53765370926072a062b632a2818271532160218270713021303210ba9676b352b3b97390738073b65361927092213043b73297b387978390733270))).map Grid.toRows)
private def box27929_4_gram7_run0 : Option (Grid 12) := box27929_4_gram7_run0Rows.map Grid.ofRows
private theorem box27929_4_gram7_run0_eq : (box27929_4_gram3_right.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b38293827390738073ba53765370926072a062b632a2818271532160218270713021303210ba9676b352b3b97390738073b65361927092213043b73297b387978390733270)) = box27929_4_gram7_run0 := by decide +kernel

private def box27929_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram7_run0.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b382938273))).map Grid.toRows)
private def box27929_4_gram7_run32 : Option (Grid 12) := box27929_4_gram7_run32Rows.map Grid.ofRows
private theorem box27929_4_gram7_run32_eq : (box27929_4_gram7_run0.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b382938273)) = box27929_4_gram7_run32 := by decide +kernel

private def box27929_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram7_run32.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a28140515321))).map Grid.toRows)
private def box27929_4_gram7_run64 : Option (Grid 12) := box27929_4_gram7_run64Rows.map Grid.ofRows
private theorem box27929_4_gram7_run64_eq : (box27929_4_gram7_run32.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a28140515321)) = box27929_4_gram7_run64 := by decide +kernel

private def box27929_4_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram7_run64.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a281435140515321))).map Grid.toRows)
private def box27929_4_gram7_run96 : Option (Grid 12) := box27929_4_gram7_run96Rows.map Grid.ofRows
private theorem box27929_4_gram7_run96_eq : (box27929_4_gram7_run64.bind (run row27929Orientation.signs 32 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a281435140515321)) = box27929_4_gram7_run96 := by decide +kernel

private def box27929_4_gram7_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram7_run96.bind (run row27929Orientation.signs 27 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba))).map Grid.toRows)
private def box27929_4_gram7_run128 : Option (Grid 12) := box27929_4_gram7_run128Rows.map Grid.ofRows
private theorem box27929_4_gram7_run128_eq : (box27929_4_gram7_run96.bind (run row27929Orientation.signs 27 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba)) = box27929_4_gram7_run128 := by decide +kernel

private theorem box27929_4_gram7_run : box27929_4_gram3_right.bind (run row27929Orientation.signs 155 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b38293827390738073ba53765370926072a062b632a2818271532160218270713021303210ba9676b352b3b97390738073b65361927092213043b73297b387978390733270) = box27929_4_gram7_run128 :=
  run_from_eq row27929Orientation.signs 32 123 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b38293827390738073ba53765370926072a062b632a2818271532160218270713021303210ba9676b352b3b97390738073b65361927092213043b73297b387978390733270 box27929_4_gram7_run0_eq (run_from_eq row27929Orientation.signs 32 91 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b382938273 box27929_4_gram7_run32_eq (run_from_eq row27929Orientation.signs 32 59 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a28140515321 box27929_4_gram7_run64_eq (run_from_eq row27929Orientation.signs 32 27 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a281435140515321 box27929_4_gram7_run96_eq (box27929_4_gram7_run128_eq))))

def box27929_4_gram7 : Tree 12 := .close 155 0x6054546364b2607240725481428182714361705164b043b075a0b4a084a0a8908290ba70b470a7408130713021305310321085ba60ba50ba64a963a980b74297b087a5969576a3b5a0b571a5b0a5a1756175a07571a48094a084ba74a17480735073b4637092ba62a162b6327632a28143514051532175a094a0a7909470a370a74071302130321064a954a885b7b287b08792a6a59695766175a08475b352b3829382739073807350737092a0627632a2814051532194a0a79094702130321060a954a885b792a69573857382739073507370926072a062a281a0815471532171302130321060a9a175a08476b375b352b38293827390738073ba53765370926072a062b632a2818271532160218270713021303210ba9676b352b3b97390738073b65361927092213043b73297b387978390733270
private theorem box27929_4_gram7_checked : box27929_4_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27929_4_gram7_run (by decide +kernel)

def box27929_4_gram3 : Tree 12 := .split 0 0x0 3 7 (69132184190016) box27929_4_gram4 box27929_4_gram7
private theorem box27929_4_gram3_checked : box27929_4_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_4_gram3_run box27929_4_gram3_left_eq box27929_4_gram3_right_eq box27929_4_gram4_checked box27929_4_gram7_checked

def box27929_4_gram1 : Tree 12 := .split 0 0x0 0 7 (71078060679256) box27929_4_gram2 box27929_4_gram3
private theorem box27929_4_gram1_checked : box27929_4_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_4_gram1_run box27929_4_gram1_left_eq box27929_4_gram1_right_eq box27929_4_gram2_checked box27929_4_gram3_checked

private def box27929_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram0_right.bind (run row27929Orientation.signs 6 0x213032102130321032702130))).map Grid.toRows)
private def box27929_4_gram8_run0 : Option (Grid 12) := box27929_4_gram8_run0Rows.map Grid.ofRows
private theorem box27929_4_gram8_run0_eq : (box27929_4_gram0_right.bind (run row27929Orientation.signs 6 0x213032102130321032702130)) = box27929_4_gram8_run0 := by decide +kernel

private theorem box27929_4_gram8_run : box27929_4_gram0_right.bind (run row27929Orientation.signs 6 0x213032102130321032702130) = box27929_4_gram8_run0 :=
  box27929_4_gram8_run0_eq

private def box27929_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram8_run0 0 0 0 7 (81687727004232) false).map Grid.toRows)
private def box27929_4_gram8_left : Option (Grid 12) := box27929_4_gram8_leftRows.map Grid.ofRows
private theorem box27929_4_gram8_left_eq : splitChild? row27929Orientation.signs box27929_4_gram8_run0 0 0 0 7 (81687727004232) false = box27929_4_gram8_left := by decide +kernel

private def box27929_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_4_gram8_run0 0 0 0 7 (81687727004232) true).map Grid.toRows)
private def box27929_4_gram8_right : Option (Grid 12) := box27929_4_gram8_rightRows.map Grid.ofRows
private theorem box27929_4_gram8_right_eq : splitChild? row27929Orientation.signs box27929_4_gram8_run0 0 0 0 7 (81687727004232) true = box27929_4_gram8_right := by decide +kernel

private def box27929_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram8_left.bind (run row27929Orientation.signs 6 0x312032878293327073203210))).map Grid.toRows)
private def box27929_4_gram9_run0 : Option (Grid 12) := box27929_4_gram9_run0Rows.map Grid.ofRows
private theorem box27929_4_gram9_run0_eq : (box27929_4_gram8_left.bind (run row27929Orientation.signs 6 0x312032878293327073203210)) = box27929_4_gram9_run0 := by decide +kernel

private theorem box27929_4_gram9_run : box27929_4_gram8_left.bind (run row27929Orientation.signs 6 0x312032878293327073203210) = box27929_4_gram9_run0 :=
  box27929_4_gram9_run0_eq

def box27929_4_gram9 : Tree 12 := .close 6 0x312032878293327073203210
private theorem box27929_4_gram9_checked : box27929_4_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27929_4_gram9_run (by decide +kernel)

private def box27929_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_4_gram8_right.bind (run row27929Orientation.signs 13 0x3210328782932130321032878293213073203210213032103270))).map Grid.toRows)
private def box27929_4_gram10_run0 : Option (Grid 12) := box27929_4_gram10_run0Rows.map Grid.ofRows
private theorem box27929_4_gram10_run0_eq : (box27929_4_gram8_right.bind (run row27929Orientation.signs 13 0x3210328782932130321032878293213073203210213032103270)) = box27929_4_gram10_run0 := by decide +kernel

private theorem box27929_4_gram10_run : box27929_4_gram8_right.bind (run row27929Orientation.signs 13 0x3210328782932130321032878293213073203210213032103270) = box27929_4_gram10_run0 :=
  box27929_4_gram10_run0_eq

def box27929_4_gram10 : Tree 12 := .close 13 0x3210328782932130321032878293213073203210213032103270
private theorem box27929_4_gram10_checked : box27929_4_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27929_4_gram10_run (by decide +kernel)

def box27929_4_gram8 : Tree 12 := .split 6 0x213032102130321032702130 0 7 (81687727004232) box27929_4_gram9 box27929_4_gram10
private theorem box27929_4_gram8_checked : box27929_4_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_4_gram8_run box27929_4_gram8_left_eq box27929_4_gram8_right_eq box27929_4_gram9_checked box27929_4_gram10_checked

def box27929_4_gram0 : Tree 12 := .split 4 0xa1847563b6537092 3 7 (114756288986714) box27929_4_gram1 box27929_4_gram8
private theorem box27929_4_gram0_checked : box27929_4_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_4_start = true :=
  Tree.checkToFrom_split_eq box27929_4_gram0_run box27929_4_gram0_left_eq box27929_4_gram0_right_eq box27929_4_gram1_checked box27929_4_gram8_checked

def box27929_4 : CoherenceTree 12 := .box box27929_4_gram0

theorem box27929_4_checked : box27929_4.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27929_4_gram0)
    box27929_4_start_eq box27929_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
