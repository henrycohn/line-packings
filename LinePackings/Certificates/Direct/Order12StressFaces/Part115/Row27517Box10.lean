module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27517_10_start : Option (Grid 12) := box27517_10_startRows.map Grid.ofRows
private theorem box27517_10_start_eq : (some (angleStart row27517Pattern row27517Cuts (208221114021707, 208590549928640))) = box27517_10_start := by decide +kernel

private def box27517_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641))).map Grid.toRows)
private def box27517_10_gram0_run0 : Option (Grid 12) := box27517_10_gram0_run0Rows.map Grid.ofRows
private theorem box27517_10_gram0_run0_eq : (box27517_10_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641)) = box27517_10_gram0_run0 := by decide +kernel

private theorem box27517_10_gram0_run : box27517_10_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641) = box27517_10_gram0_run0 :=
  box27517_10_gram0_run0_eq

private def box27517_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram0_run0 0 0 4 10 (115751212583107) false).map Grid.toRows)
private def box27517_10_gram0_left : Option (Grid 12) := box27517_10_gram0_leftRows.map Grid.ofRows
private theorem box27517_10_gram0_left_eq : splitChild? row27517Orientation.signs box27517_10_gram0_run0 0 0 4 10 (115751212583107) false = box27517_10_gram0_left := by decide +kernel

private def box27517_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram0_run0 0 0 4 10 (115751212583107) true).map Grid.toRows)
private def box27517_10_gram0_right : Option (Grid 12) := box27517_10_gram0_rightRows.map Grid.ofRows
private theorem box27517_10_gram0_right_eq : splitChild? row27517Orientation.signs box27517_10_gram0_run0 0 0 4 10 (115751212583107) true = box27517_10_gram0_right := by decide +kernel

private def box27517_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_10_gram1_run0 : Option (Grid 12) := box27517_10_gram1_run0Rows.map Grid.ofRows
private theorem box27517_10_gram1_run0_eq : (box27517_10_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_10_gram1_run0 := by decide +kernel

private theorem box27517_10_gram1_run : box27517_10_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_10_gram1_run0 :=
  box27517_10_gram1_run0_eq

private def box27517_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram1_run0 0 0 4 11 (-97084040404655) false).map Grid.toRows)
private def box27517_10_gram1_left : Option (Grid 12) := box27517_10_gram1_leftRows.map Grid.ofRows
private theorem box27517_10_gram1_left_eq : splitChild? row27517Orientation.signs box27517_10_gram1_run0 0 0 4 11 (-97084040404655) false = box27517_10_gram1_left := by decide +kernel

private def box27517_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram1_run0 0 0 4 11 (-97084040404655) true).map Grid.toRows)
private def box27517_10_gram1_right : Option (Grid 12) := box27517_10_gram1_rightRows.map Grid.ofRows
private theorem box27517_10_gram1_right_eq : splitChild? row27517Orientation.signs box27517_10_gram1_run0 0 0 4 11 (-97084040404655) true = box27517_10_gram1_right := by decide +kernel

private def box27517_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram1_left.bind (run row27517Orientation.signs 11 0x9264403196b465b143b1b431543143b942b6a1b5b184))).map Grid.toRows)
private def box27517_10_gram2_run0 : Option (Grid 12) := box27517_10_gram2_run0Rows.map Grid.ofRows
private theorem box27517_10_gram2_run0_eq : (box27517_10_gram1_left.bind (run row27517Orientation.signs 11 0x9264403196b465b143b1b431543143b942b6a1b5b184)) = box27517_10_gram2_run0 := by decide +kernel

private theorem box27517_10_gram2_run : box27517_10_gram1_left.bind (run row27517Orientation.signs 11 0x9264403196b465b143b1b431543143b942b6a1b5b184) = box27517_10_gram2_run0 :=
  box27517_10_gram2_run0_eq

private def box27517_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram2_run0 0 0 4 10 (73201915044437) false).map Grid.toRows)
private def box27517_10_gram2_left : Option (Grid 12) := box27517_10_gram2_leftRows.map Grid.ofRows
private theorem box27517_10_gram2_left_eq : splitChild? row27517Orientation.signs box27517_10_gram2_run0 0 0 4 10 (73201915044437) false = box27517_10_gram2_left := by decide +kernel

private def box27517_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram2_run0 0 0 4 10 (73201915044437) true).map Grid.toRows)
private def box27517_10_gram2_right : Option (Grid 12) := box27517_10_gram2_rightRows.map Grid.ofRows
private theorem box27517_10_gram2_right_eq : splitChild? row27517Orientation.signs box27517_10_gram2_run0 0 0 4 10 (73201915044437) true = box27517_10_gram2_right := by decide +kernel

private def box27517_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram2_left.bind (run row27517Orientation.signs 32 0xb2a4b264a4b2b462a2b1b2a121303210a1b5b1a5329552a4b26492649253a1b2b1a2b4622130321052baa287a1b53295968582a452a421a4a274b174b26492649672867271627642924054ba42a742a682a4))).map Grid.toRows)
private def box27517_10_gram3_run0 : Option (Grid 12) := box27517_10_gram3_run0Rows.map Grid.ofRows
private theorem box27517_10_gram3_run0_eq : (box27517_10_gram2_left.bind (run row27517Orientation.signs 32 0xb2a4b264a4b2b462a2b1b2a121303210a1b5b1a5329552a4b26492649253a1b2b1a2b4622130321052baa287a1b53295968582a452a421a4a274b174b26492649672867271627642924054ba42a742a682a4)) = box27517_10_gram3_run0 := by decide +kernel

private def box27517_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram3_run0.bind (run row27517Orientation.signs 9 0xb2a4b264a4b2b462a2b1b2a121303210a1b5))).map Grid.toRows)
private def box27517_10_gram3_run32 : Option (Grid 12) := box27517_10_gram3_run32Rows.map Grid.ofRows
private theorem box27517_10_gram3_run32_eq : (box27517_10_gram3_run0.bind (run row27517Orientation.signs 9 0xb2a4b264a4b2b462a2b1b2a121303210a1b5)) = box27517_10_gram3_run32 := by decide +kernel

private theorem box27517_10_gram3_run : box27517_10_gram2_left.bind (run row27517Orientation.signs 41 0xb2a4b264a4b2b462a2b1b2a121303210a1b5b1a5329552a4b26492649253a1b2b1a2b4622130321052baa287a1b53295968582a452a421a4a274b174b26492649672867271627642924054ba42a742a682a4) = box27517_10_gram3_run32 :=
  run_from_eq row27517Orientation.signs 32 9 0xb2a4b264a4b2b462a2b1b2a121303210a1b5b1a5329552a4b26492649253a1b2b1a2b4622130321052baa287a1b53295968582a452a421a4a274b174b26492649672867271627642924054ba42a742a682a4 box27517_10_gram3_run0_eq (box27517_10_gram3_run32_eq)

def box27517_10_gram3 : Tree 12 := .close 41 0xb2a4b264a4b2b462a2b1b2a121303210a1b5b1a5329552a4b26492649253a1b2b1a2b4622130321052baa287a1b53295968582a452a421a4a274b174b26492649672867271627642924054ba42a742a682a4
private theorem box27517_10_gram3_checked : box27517_10_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_10_gram3_run (by decide +kernel)

private def box27517_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram2_right.bind (run row27517Orientation.signs 32 0x321032a621a6a386639461948672a6b176b182b1b8a1b7a14351a34154ba81a721a7a1b5b1a596b476b491b471b461b471a4b2649143a4b163b1b4a1a1b5b1a5a1b4))).map Grid.toRows)
private def box27517_10_gram4_run0 : Option (Grid 12) := box27517_10_gram4_run0Rows.map Grid.ofRows
private theorem box27517_10_gram4_run0_eq : (box27517_10_gram2_right.bind (run row27517Orientation.signs 32 0x321032a621a6a386639461948672a6b176b182b1b8a1b7a14351a34154ba81a721a7a1b5b1a596b476b491b471b461b471a4b2649143a4b163b1b4a1a1b5b1a5a1b4)) = box27517_10_gram4_run0 := by decide +kernel

private def box27517_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram4_run0.bind (run row27517Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27517_10_gram4_run32 : Option (Grid 12) := box27517_10_gram4_run32Rows.map Grid.ofRows
private theorem box27517_10_gram4_run32_eq : (box27517_10_gram4_run0.bind (run row27517Orientation.signs 1 0x3210)) = box27517_10_gram4_run32 := by decide +kernel

private theorem box27517_10_gram4_run : box27517_10_gram2_right.bind (run row27517Orientation.signs 33 0x321032a621a6a386639461948672a6b176b182b1b8a1b7a14351a34154ba81a721a7a1b5b1a596b476b491b471b461b471a4b2649143a4b163b1b4a1a1b5b1a5a1b4) = box27517_10_gram4_run32 :=
  run_from_eq row27517Orientation.signs 32 1 0x321032a621a6a386639461948672a6b176b182b1b8a1b7a14351a34154ba81a721a7a1b5b1a596b476b491b471b461b471a4b2649143a4b163b1b4a1a1b5b1a5a1b4 box27517_10_gram4_run0_eq (box27517_10_gram4_run32_eq)

def box27517_10_gram4 : Tree 12 := .close 33 0x321032a621a6a386639461948672a6b176b182b1b8a1b7a14351a34154ba81a721a7a1b5b1a596b476b491b471b461b471a4b2649143a4b163b1b4a1a1b5b1a5a1b4
private theorem box27517_10_gram4_checked : box27517_10_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_10_gram4_run (by decide +kernel)

def box27517_10_gram2 : Tree 12 := .split 11 0x9264403196b465b143b1b431543143b942b6a1b5b184 4 10 (73201915044437) box27517_10_gram3 box27517_10_gram4
private theorem box27517_10_gram2_checked : box27517_10_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_10_gram2_run box27517_10_gram2_left_eq box27517_10_gram2_right_eq box27517_10_gram3_checked box27517_10_gram4_checked

private def box27517_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4))).map Grid.toRows)
private def box27517_10_gram5_run0 : Option (Grid 12) := box27517_10_gram5_run0Rows.map Grid.ofRows
private theorem box27517_10_gram5_run0_eq : (box27517_10_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4)) = box27517_10_gram5_run0 := by decide +kernel

private theorem box27517_10_gram5_run : box27517_10_gram1_right.bind (run row27517Orientation.signs 2 0xb06196b4) = box27517_10_gram5_run0 :=
  box27517_10_gram5_run0_eq

private def box27517_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram5_run0 0 0 4 10 (73201915044437) false).map Grid.toRows)
private def box27517_10_gram5_left : Option (Grid 12) := box27517_10_gram5_leftRows.map Grid.ofRows
private theorem box27517_10_gram5_left_eq : splitChild? row27517Orientation.signs box27517_10_gram5_run0 0 0 4 10 (73201915044437) false = box27517_10_gram5_left := by decide +kernel

private def box27517_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram5_run0 0 0 4 10 (73201915044437) true).map Grid.toRows)
private def box27517_10_gram5_right : Option (Grid 12) := box27517_10_gram5_rightRows.map Grid.ofRows
private theorem box27517_10_gram5_right_eq : splitChild? row27517Orientation.signs box27517_10_gram5_run0 0 0 4 10 (73201915044437) true = box27517_10_gram5_right := by decide +kernel

private def box27517_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram5_left.bind (run row27517Orientation.signs 32 0x73927320321032979273709221307320321032979253709232702130732032103295925370925281213032105297329575a482a452a421a4a27497649264764254ba42a742a6))).map Grid.toRows)
private def box27517_10_gram6_run0 : Option (Grid 12) := box27517_10_gram6_run0Rows.map Grid.ofRows
private theorem box27517_10_gram6_run0_eq : (box27517_10_gram5_left.bind (run row27517Orientation.signs 32 0x73927320321032979273709221307320321032979253709232702130732032103295925370925281213032105297329575a482a452a421a4a27497649264764254ba42a742a6)) = box27517_10_gram6_run0 := by decide +kernel

private def box27517_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram6_run0.bind (run row27517Orientation.signs 3 0x739273203210))).map Grid.toRows)
private def box27517_10_gram6_run32 : Option (Grid 12) := box27517_10_gram6_run32Rows.map Grid.ofRows
private theorem box27517_10_gram6_run32_eq : (box27517_10_gram6_run0.bind (run row27517Orientation.signs 3 0x739273203210)) = box27517_10_gram6_run32 := by decide +kernel

private theorem box27517_10_gram6_run : box27517_10_gram5_left.bind (run row27517Orientation.signs 35 0x73927320321032979273709221307320321032979253709232702130732032103295925370925281213032105297329575a482a452a421a4a27497649264764254ba42a742a6) = box27517_10_gram6_run32 :=
  run_from_eq row27517Orientation.signs 32 3 0x73927320321032979273709221307320321032979253709232702130732032103295925370925281213032105297329575a482a452a421a4a27497649264764254ba42a742a6 box27517_10_gram6_run0_eq (box27517_10_gram6_run32_eq)

def box27517_10_gram6 : Tree 12 := .close 35 0x73927320321032979273709221307320321032979253709232702130732032103295925370925281213032105297329575a482a452a421a4a27497649264764254ba42a742a6
private theorem box27517_10_gram6_checked : box27517_10_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_10_gram6_run (by decide +kernel)

private def box27517_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram5_right.bind (run row27517Orientation.signs 10 0x65b1a1b5b1a5a1b5b1a5a1b5b1a5a184508484a7))).map Grid.toRows)
private def box27517_10_gram7_run0 : Option (Grid 12) := box27517_10_gram7_run0Rows.map Grid.ofRows
private theorem box27517_10_gram7_run0_eq : (box27517_10_gram5_right.bind (run row27517Orientation.signs 10 0x65b1a1b5b1a5a1b5b1a5a1b5b1a5a184508484a7)) = box27517_10_gram7_run0 := by decide +kernel

private theorem box27517_10_gram7_run : box27517_10_gram5_right.bind (run row27517Orientation.signs 10 0x65b1a1b5b1a5a1b5b1a5a1b5b1a5a184508484a7) = box27517_10_gram7_run0 :=
  box27517_10_gram7_run0_eq

private def box27517_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram7_run0 0 0 4 11 (-61836100944557) false).map Grid.toRows)
private def box27517_10_gram7_left : Option (Grid 12) := box27517_10_gram7_leftRows.map Grid.ofRows
private theorem box27517_10_gram7_left_eq : splitChild? row27517Orientation.signs box27517_10_gram7_run0 0 0 4 11 (-61836100944557) false = box27517_10_gram7_left := by decide +kernel

private def box27517_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram7_run0 0 0 4 11 (-61836100944557) true).map Grid.toRows)
private def box27517_10_gram7_right : Option (Grid 12) := box27517_10_gram7_rightRows.map Grid.ofRows
private theorem box27517_10_gram7_right_eq : splitChild? row27517Orientation.signs box27517_10_gram7_run0 0 0 4 11 (-61836100944557) true = box27517_10_gram7_right := by decide +kernel

private def box27517_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram7_left.bind (run row27517Orientation.signs 5 0x86956094a0b191b4b094))).map Grid.toRows)
private def box27517_10_gram8_run0 : Option (Grid 12) := box27517_10_gram8_run0Rows.map Grid.ofRows
private theorem box27517_10_gram8_run0_eq : (box27517_10_gram7_left.bind (run row27517Orientation.signs 5 0x86956094a0b191b4b094)) = box27517_10_gram8_run0 := by decide +kernel

private theorem box27517_10_gram8_run : box27517_10_gram7_left.bind (run row27517Orientation.signs 5 0x86956094a0b191b4b094) = box27517_10_gram8_run0 :=
  box27517_10_gram8_run0_eq

private def box27517_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram8_run0 0 0 4 10 (94476563813772) false).map Grid.toRows)
private def box27517_10_gram8_left : Option (Grid 12) := box27517_10_gram8_leftRows.map Grid.ofRows
private theorem box27517_10_gram8_left_eq : splitChild? row27517Orientation.signs box27517_10_gram8_run0 0 0 4 10 (94476563813772) false = box27517_10_gram8_left := by decide +kernel

private def box27517_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram8_run0 0 0 4 10 (94476563813772) true).map Grid.toRows)
private def box27517_10_gram8_right : Option (Grid 12) := box27517_10_gram8_rightRows.map Grid.ofRows
private theorem box27517_10_gram8_right_eq : splitChild? row27517Orientation.signs box27517_10_gram8_run0 0 0 4 10 (94476563813772) true = box27517_10_gram8_right := by decide +kernel

private def box27517_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram8_left.bind (run row27517Orientation.signs 32 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5b1a5738576a481a480a450a47384918498649853a062a6b176b1a0516021a1b5b1a5438586a485a475a482a471a421a4a184548184a742a742a6a1b5b1a5a184))).map Grid.toRows)
private def box27517_10_gram9_run0 : Option (Grid 12) := box27517_10_gram9_run0Rows.map Grid.ofRows
private theorem box27517_10_gram9_run0_eq : (box27517_10_gram8_left.bind (run row27517Orientation.signs 32 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5b1a5738576a481a480a450a47384918498649853a062a6b176b1a0516021a1b5b1a5438586a485a475a482a471a421a4a184548184a742a742a6a1b5b1a5a184)) = box27517_10_gram9_run0 := by decide +kernel

private def box27517_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram9_run0.bind (run row27517Orientation.signs 31 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5))).map Grid.toRows)
private def box27517_10_gram9_run32 : Option (Grid 12) := box27517_10_gram9_run32Rows.map Grid.ofRows
private theorem box27517_10_gram9_run32_eq : (box27517_10_gram9_run0.bind (run row27517Orientation.signs 31 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5)) = box27517_10_gram9_run32 := by decide +kernel

private theorem box27517_10_gram9_run : box27517_10_gram8_left.bind (run row27517Orientation.signs 63 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5b1a5738576a481a480a450a47384918498649853a062a6b176b1a0516021a1b5b1a5438586a485a475a482a471a421a4a184548184a742a742a6a1b5b1a5a184) = box27517_10_gram9_run32 :=
  run_from_eq row27517Orientation.signs 32 31 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5b1a5738576a481a480a450a47384918498649853a062a6b176b1a0516021a1b5b1a5438586a485a475a482a471a421a4a184548184a742a742a6a1b5b1a5a184 box27517_10_gram9_run0_eq (box27517_10_gram9_run32_eq)

def box27517_10_gram9 : Tree 12 := .close 63 0x612021a6a1b5b1a561946094a18481939183908380737062a6b140a1a0518031a1b5b1a591b476a481a4619460949184986491838672a062a6b140a1a1b5b1a5738576a481a480a450a47384918498649853a062a6b176b1a0516021a1b5b1a5438586a485a475a482a471a421a4a184548184a742a742a6a1b5b1a5a184
private theorem box27517_10_gram9_checked : box27517_10_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27517_10_gram9_run (by decide +kernel)

private def box27517_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram8_right.bind (run row27517Orientation.signs 16 0xa1b5b1a5b194a1848193918391b481a49174986484a7a1b5b1a586a471a4a184))).map Grid.toRows)
private def box27517_10_gram10_run0 : Option (Grid 12) := box27517_10_gram10_run0Rows.map Grid.ofRows
private theorem box27517_10_gram10_run0_eq : (box27517_10_gram8_right.bind (run row27517Orientation.signs 16 0xa1b5b1a5b194a1848193918391b481a49174986484a7a1b5b1a586a471a4a184)) = box27517_10_gram10_run0 := by decide +kernel

private theorem box27517_10_gram10_run : box27517_10_gram8_right.bind (run row27517Orientation.signs 16 0xa1b5b1a5b194a1848193918391b481a49174986484a7a1b5b1a586a471a4a184) = box27517_10_gram10_run0 :=
  box27517_10_gram10_run0_eq

def box27517_10_gram10 : Tree 12 := .close 16 0xa1b5b1a5b194a1848193918391b481a49174986484a7a1b5b1a586a471a4a184
private theorem box27517_10_gram10_checked : box27517_10_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_10_gram10_run (by decide +kernel)

def box27517_10_gram8 : Tree 12 := .split 5 0x86956094a0b191b4b094 4 10 (94476563813772) box27517_10_gram9 box27517_10_gram10
private theorem box27517_10_gram8_checked : box27517_10_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27517_10_gram8_run box27517_10_gram8_left_eq box27517_10_gram8_right_eq box27517_10_gram9_checked box27517_10_gram10_checked

private def box27517_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram7_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_10_gram11_run0 : Option (Grid 12) := box27517_10_gram11_run0Rows.map Grid.ofRows
private theorem box27517_10_gram11_run0_eq : (box27517_10_gram7_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_10_gram11_run0 := by decide +kernel

private theorem box27517_10_gram11_run : box27517_10_gram7_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_10_gram11_run0 :=
  box27517_10_gram11_run0_eq

def box27517_10_gram11 : Tree 12 := .close 1 0x96b4
private theorem box27517_10_gram11_checked : box27517_10_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27517_10_gram11_run (by decide +kernel)

def box27517_10_gram7 : Tree 12 := .split 10 0x65b1a1b5b1a5a1b5b1a5a1b5b1a5a184508484a7 4 11 (-61836100944557) box27517_10_gram8 box27517_10_gram11
private theorem box27517_10_gram7_checked : box27517_10_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_10_gram7_run box27517_10_gram7_left_eq box27517_10_gram7_right_eq box27517_10_gram8_checked box27517_10_gram11_checked

def box27517_10_gram5 : Tree 12 := .split 2 0xb06196b4 4 10 (73201915044437) box27517_10_gram6 box27517_10_gram7
private theorem box27517_10_gram5_checked : box27517_10_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_10_gram5_run box27517_10_gram5_left_eq box27517_10_gram5_right_eq box27517_10_gram6_checked box27517_10_gram7_checked

def box27517_10_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-97084040404655) box27517_10_gram2 box27517_10_gram5
private theorem box27517_10_gram1_checked : box27517_10_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_10_gram1_run box27517_10_gram1_left_eq box27517_10_gram1_right_eq box27517_10_gram2_checked box27517_10_gram5_checked

private def box27517_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram0_right.bind (run row27517Orientation.signs 7 0xa1b5b1a5a1b5b1a5a1b5b1a5a164))).map Grid.toRows)
private def box27517_10_gram12_run0 : Option (Grid 12) := box27517_10_gram12_run0Rows.map Grid.ofRows
private theorem box27517_10_gram12_run0_eq : (box27517_10_gram0_right.bind (run row27517Orientation.signs 7 0xa1b5b1a5a1b5b1a5a1b5b1a5a164)) = box27517_10_gram12_run0 := by decide +kernel

private theorem box27517_10_gram12_run : box27517_10_gram0_right.bind (run row27517Orientation.signs 7 0xa1b5b1a5a1b5b1a5a1b5b1a5a164) = box27517_10_gram12_run0 :=
  box27517_10_gram12_run0_eq

private def box27517_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram12_run0 0 0 4 11 (-66744663164861) false).map Grid.toRows)
private def box27517_10_gram12_left : Option (Grid 12) := box27517_10_gram12_leftRows.map Grid.ofRows
private theorem box27517_10_gram12_left_eq : splitChild? row27517Orientation.signs box27517_10_gram12_run0 0 0 4 11 (-66744663164861) false = box27517_10_gram12_left := by decide +kernel

private def box27517_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_10_gram12_run0 0 0 4 11 (-66744663164861) true).map Grid.toRows)
private def box27517_10_gram12_right : Option (Grid 12) := box27517_10_gram12_rightRows.map Grid.ofRows
private theorem box27517_10_gram12_right_eq : splitChild? row27517Orientation.signs box27517_10_gram12_run0 0 0 4 11 (-66744663164861) true = box27517_10_gram12_right := by decide +kernel

private def box27517_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram12_left.bind (run row27517Orientation.signs 6 0xa48184a7a1b5b1a5a1b4a4b1))).map Grid.toRows)
private def box27517_10_gram13_run0 : Option (Grid 12) := box27517_10_gram13_run0Rows.map Grid.ofRows
private theorem box27517_10_gram13_run0_eq : (box27517_10_gram12_left.bind (run row27517Orientation.signs 6 0xa48184a7a1b5b1a5a1b4a4b1)) = box27517_10_gram13_run0 := by decide +kernel

private theorem box27517_10_gram13_run : box27517_10_gram12_left.bind (run row27517Orientation.signs 6 0xa48184a7a1b5b1a5a1b4a4b1) = box27517_10_gram13_run0 :=
  box27517_10_gram13_run0_eq

def box27517_10_gram13 : Tree 12 := .close 6 0xa48184a7a1b5b1a5a1b4a4b1
private theorem box27517_10_gram13_checked : box27517_10_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27517_10_gram13_run (by decide +kernel)

private def box27517_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_10_gram12_right.bind (run row27517Orientation.signs 2 0xb49696b4))).map Grid.toRows)
private def box27517_10_gram14_run0 : Option (Grid 12) := box27517_10_gram14_run0Rows.map Grid.ofRows
private theorem box27517_10_gram14_run0_eq : (box27517_10_gram12_right.bind (run row27517Orientation.signs 2 0xb49696b4)) = box27517_10_gram14_run0 := by decide +kernel

private theorem box27517_10_gram14_run : box27517_10_gram12_right.bind (run row27517Orientation.signs 2 0xb49696b4) = box27517_10_gram14_run0 :=
  box27517_10_gram14_run0_eq

def box27517_10_gram14 : Tree 12 := .close 2 0xb49696b4
private theorem box27517_10_gram14_checked : box27517_10_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27517_10_gram14_run (by decide +kernel)

def box27517_10_gram12 : Tree 12 := .split 7 0xa1b5b1a5a1b5b1a5a1b5b1a5a164 4 11 (-66744663164861) box27517_10_gram13 box27517_10_gram14
private theorem box27517_10_gram12_checked : box27517_10_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_10_gram12_run box27517_10_gram12_left_eq box27517_10_gram12_right_eq box27517_10_gram13_checked box27517_10_gram14_checked

def box27517_10_gram0 : Tree 12 := .split 6 0xb39798535481b26152618641 4 10 (115751212583107) box27517_10_gram1 box27517_10_gram12
private theorem box27517_10_gram0_checked : box27517_10_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_10_start = true :=
  Tree.checkToFrom_split_eq box27517_10_gram0_run box27517_10_gram0_left_eq box27517_10_gram0_right_eq box27517_10_gram1_checked box27517_10_gram12_checked

def box27517_10 : CoherenceTree 12 := .box box27517_10_gram0

theorem box27517_10_checked : box27517_10.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27517_10_gram0)
    box27517_10_start_eq box27517_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
