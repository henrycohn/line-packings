module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14.Bounds

/-! # Gram checks for row 11395 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11395_14_gram32_run : box11395_14_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram0_right

private def box11395_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram0_right 0 0 3 6 (141226945713246) false).map Grid.toRows)
private def box11395_14_gram32_left : Option (Grid 12) := box11395_14_gram32_leftRows.map Grid.ofRows
private theorem box11395_14_gram32_left_eq : splitChild? row11395Orientation.signs box11395_14_gram0_right 0 0 3 6 (141226945713246) false = box11395_14_gram32_left := by decide +kernel

private def box11395_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram0_right 0 0 3 6 (141226945713246) true).map Grid.toRows)
private def box11395_14_gram32_right : Option (Grid 12) := box11395_14_gram32_rightRows.map Grid.ofRows
private theorem box11395_14_gram32_right_eq : splitChild? row11395Orientation.signs box11395_14_gram0_right 0 0 3 6 (141226945713246) true = box11395_14_gram32_right := by decide +kernel

private theorem box11395_14_gram33_run : box11395_14_gram32_left.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram32_left :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram32_left

private def box11395_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram32_left 0 0 2 3 (82474654515499) false).map Grid.toRows)
private def box11395_14_gram33_left : Option (Grid 12) := box11395_14_gram33_leftRows.map Grid.ofRows
private theorem box11395_14_gram33_left_eq : splitChild? row11395Orientation.signs box11395_14_gram32_left 0 0 2 3 (82474654515499) false = box11395_14_gram33_left := by decide +kernel

private def box11395_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram32_left 0 0 2 3 (82474654515499) true).map Grid.toRows)
private def box11395_14_gram33_right : Option (Grid 12) := box11395_14_gram33_rightRows.map Grid.ofRows
private theorem box11395_14_gram33_right_eq : splitChild? row11395Orientation.signs box11395_14_gram32_left 0 0 2 3 (82474654515499) true = box11395_14_gram33_right := by decide +kernel

private theorem box11395_14_gram34_run : box11395_14_gram33_left.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram33_left :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram33_left

private def box11395_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram33_left 0 0 3 6 (107175707698616) false).map Grid.toRows)
private def box11395_14_gram34_left : Option (Grid 12) := box11395_14_gram34_leftRows.map Grid.ofRows
private theorem box11395_14_gram34_left_eq : splitChild? row11395Orientation.signs box11395_14_gram33_left 0 0 3 6 (107175707698616) false = box11395_14_gram34_left := by decide +kernel

private def box11395_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram33_left 0 0 3 6 (107175707698616) true).map Grid.toRows)
private def box11395_14_gram34_right : Option (Grid 12) := box11395_14_gram34_rightRows.map Grid.ofRows
private theorem box11395_14_gram34_right_eq : splitChild? row11395Orientation.signs box11395_14_gram33_left 0 0 3 6 (107175707698616) true = box11395_14_gram34_right := by decide +kernel

private def box11395_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram34_left.bind (run row11395Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11395_14_gram35_run0 : Option (Grid 12) := box11395_14_gram35_run0Rows.map Grid.ofRows
private theorem box11395_14_gram35_run0_eq : (box11395_14_gram34_left.bind (run row11395Orientation.signs 1 0x6130)) = box11395_14_gram35_run0 := by decide +kernel

private theorem box11395_14_gram35_run : box11395_14_gram34_left.bind (run row11395Orientation.signs 1 0x6130) = box11395_14_gram35_run0 :=
  box11395_14_gram35_run0_eq

private def box11395_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram35_run0 0 0 2 3 (55626508387104) false).map Grid.toRows)
private def box11395_14_gram35_left : Option (Grid 12) := box11395_14_gram35_leftRows.map Grid.ofRows
private theorem box11395_14_gram35_left_eq : splitChild? row11395Orientation.signs box11395_14_gram35_run0 0 0 2 3 (55626508387104) false = box11395_14_gram35_left := by decide +kernel

private def box11395_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram35_run0 0 0 2 3 (55626508387104) true).map Grid.toRows)
private def box11395_14_gram35_right : Option (Grid 12) := box11395_14_gram35_rightRows.map Grid.ofRows
private theorem box11395_14_gram35_right_eq : splitChild? row11395Orientation.signs box11395_14_gram35_run0 0 0 2 3 (55626508387104) true = box11395_14_gram35_right := by decide +kernel

private def box11395_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram35_left.bind (run row11395Orientation.signs 27 0xb084b263b372b072b480b263b372b072b263b3724210b263b3724031b263b372b263b372438181707032b27672858253763282712130))).map Grid.toRows)
private def box11395_14_gram36_run0 : Option (Grid 12) := box11395_14_gram36_run0Rows.map Grid.ofRows
private theorem box11395_14_gram36_run0_eq : (box11395_14_gram35_left.bind (run row11395Orientation.signs 27 0xb084b263b372b072b480b263b372b072b263b3724210b263b3724031b263b372b263b372438181707032b27672858253763282712130)) = box11395_14_gram36_run0 := by decide +kernel

private theorem box11395_14_gram36_run : box11395_14_gram35_left.bind (run row11395Orientation.signs 27 0xb084b263b372b072b480b263b372b072b263b3724210b263b3724031b263b372b263b372438181707032b27672858253763282712130) = box11395_14_gram36_run0 :=
  box11395_14_gram36_run0_eq

private def box11395_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram36_run0 0 0 3 6 (90150088691301) false).map Grid.toRows)
private def box11395_14_gram36_left : Option (Grid 12) := box11395_14_gram36_leftRows.map Grid.ofRows
private theorem box11395_14_gram36_left_eq : splitChild? row11395Orientation.signs box11395_14_gram36_run0 0 0 3 6 (90150088691301) false = box11395_14_gram36_left := by decide +kernel

private def box11395_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram36_run0 0 0 3 6 (90150088691301) true).map Grid.toRows)
private def box11395_14_gram36_right : Option (Grid 12) := box11395_14_gram36_rightRows.map Grid.ofRows
private theorem box11395_14_gram36_right_eq : splitChild? row11395Orientation.signs box11395_14_gram36_run0 0 0 3 6 (90150088691301) true = box11395_14_gram36_right := by decide +kernel

private def box11395_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram36_left.bind (run row11395Orientation.signs 10 0xb263b37297b6b26376b2b37296a7b26376536532))).map Grid.toRows)
private def box11395_14_gram37_run0 : Option (Grid 12) := box11395_14_gram37_run0Rows.map Grid.ofRows
private theorem box11395_14_gram37_run0_eq : (box11395_14_gram36_left.bind (run row11395Orientation.signs 10 0xb263b37297b6b26376b2b37296a7b26376536532)) = box11395_14_gram37_run0 := by decide +kernel

private theorem box11395_14_gram37_run : box11395_14_gram36_left.bind (run row11395Orientation.signs 10 0xb263b37297b6b26376b2b37296a7b26376536532) = box11395_14_gram37_run0 :=
  box11395_14_gram37_run0_eq

private def box11395_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram37_run0 0 0 2 3 (42202435322907) false).map Grid.toRows)
private def box11395_14_gram37_left : Option (Grid 12) := box11395_14_gram37_leftRows.map Grid.ofRows
private theorem box11395_14_gram37_left_eq : splitChild? row11395Orientation.signs box11395_14_gram37_run0 0 0 2 3 (42202435322907) false = box11395_14_gram37_left := by decide +kernel

private def box11395_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram37_run0 0 0 2 3 (42202435322907) true).map Grid.toRows)
private def box11395_14_gram37_right : Option (Grid 12) := box11395_14_gram37_rightRows.map Grid.ofRows
private theorem box11395_14_gram37_right_eq : splitChild? row11395Orientation.signs box11395_14_gram37_run0 0 0 2 3 (42202435322907) true = box11395_14_gram37_right := by decide +kernel

private def box11395_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram37_left.bind (run row11395Orientation.signs 32 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b3729172b072b362b1327132703240314321b48092b692a6a2867285b875b15480b3b573b563b263b063865382534253b372b36265325132603240314321b4802130))).map Grid.toRows)
private def box11395_14_gram38_run0 : Option (Grid 12) := box11395_14_gram38_run0Rows.map Grid.ofRows
private theorem box11395_14_gram38_run0_eq : (box11395_14_gram37_left.bind (run row11395Orientation.signs 32 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b3729172b072b362b1327132703240314321b48092b692a6a2867285b875b15480b3b573b563b263b063865382534253b372b36265325132603240314321b4802130)) = box11395_14_gram38_run0 := by decide +kernel

private def box11395_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram38_run0.bind (run row11395Orientation.signs 19 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b372))).map Grid.toRows)
private def box11395_14_gram38_run32 : Option (Grid 12) := box11395_14_gram38_run32Rows.map Grid.ofRows
private theorem box11395_14_gram38_run32_eq : (box11395_14_gram38_run0.bind (run row11395Orientation.signs 19 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b372)) = box11395_14_gram38_run32 := by decide +kernel

private theorem box11395_14_gram38_run : box11395_14_gram37_left.bind (run row11395Orientation.signs 51 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b3729172b072b362b1327132703240314321b48092b692a6a2867285b875b15480b3b573b563b263b063865382534253b372b36265325132603240314321b4802130) = box11395_14_gram38_run32 :=
  run_from_eq row11395Orientation.signs 32 19 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b3729172b072b362b1327132703240314321b48092b692a6a2867285b875b15480b3b573b563b263b063865382534253b372b36265325132603240314321b4802130 box11395_14_gram38_run0_eq (box11395_14_gram38_run32_eq)

def box11395_14_gram38 : Tree 12 := .close 51 0xb15451b3b573b563b453b372b362b5326532b132431040b821b732b6b194b573b26391b2b3729172b072b362b1327132703240314321b48092b692a6a2867285b875b15480b3b573b563b263b063865382534253b372b36265325132603240314321b4802130
private theorem box11395_14_gram38_checked : box11395_14_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram38_run (by decide +kernel)

private def box11395_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram39_run0 : Option (Grid 12) := box11395_14_gram39_run0Rows.map Grid.ofRows
private theorem box11395_14_gram39_run0_eq : (box11395_14_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram39_run0 := by decide +kernel

private theorem box11395_14_gram39_run : box11395_14_gram37_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram39_run0 :=
  box11395_14_gram39_run0_eq

def box11395_14_gram39 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram39_checked : box11395_14_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram39_run (by decide +kernel)

def box11395_14_gram37 : Tree 12 := .split 10 0xb263b37297b6b26376b2b37296a7b26376536532 2 3 (42202435322907) box11395_14_gram38 box11395_14_gram39
private theorem box11395_14_gram37_checked : box11395_14_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram37_run box11395_14_gram37_left_eq box11395_14_gram37_right_eq box11395_14_gram38_checked box11395_14_gram39_checked

private def box11395_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram36_right.bind (run row11395Orientation.signs 32 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653765382538153814376b2b3728172b3626532613251323241b4802130432040b832b680b3b873b263b063b372b362b480b08480b3b873b263b063b372b362b480))).map Grid.toRows)
private def box11395_14_gram40_run0 : Option (Grid 12) := box11395_14_gram40_run0Rows.map Grid.ofRows
private theorem box11395_14_gram40_run0_eq : (box11395_14_gram36_right.bind (run row11395Orientation.signs 32 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653765382538153814376b2b3728172b3626532613251323241b4802130432040b832b680b3b873b263b063b372b362b480b08480b3b873b263b063b372b362b480)) = box11395_14_gram40_run0 := by decide +kernel

private def box11395_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram40_run0.bind (run row11395Orientation.signs 17 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653))).map Grid.toRows)
private def box11395_14_gram40_run32 : Option (Grid 12) := box11395_14_gram40_run32Rows.map Grid.ofRows
private theorem box11395_14_gram40_run32_eq : (box11395_14_gram40_run0.bind (run row11395Orientation.signs 17 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653)) = box11395_14_gram40_run32 := by decide +kernel

private theorem box11395_14_gram40_run : box11395_14_gram36_right.bind (run row11395Orientation.signs 49 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653765382538153814376b2b3728172b3626532613251323241b4802130432040b832b680b3b873b263b063b372b362b480b08480b3b873b263b063b372b362b480) = box11395_14_gram40_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653765382538153814376b2b3728172b3626532613251323241b4802130432040b832b680b3b873b263b063b372b362b480b08480b3b873b263b063b372b362b480 box11395_14_gram40_run0_eq (box11395_14_gram40_run32_eq)

def box11395_14_gram40 : Tree 12 := .close 49 0x21b6217661b5b28572858265b165b15465b3b1837183618351838673b573b5638653765382538153814376b2b3728172b3626532613251323241b4802130432040b832b680b3b873b263b063b372b362b480b08480b3b873b263b063b372b362b480
private theorem box11395_14_gram40_checked : box11395_14_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram40_run (by decide +kernel)

def box11395_14_gram36 : Tree 12 := .split 27 0xb084b263b372b072b480b263b372b072b263b3724210b263b3724031b263b372b263b372438181707032b27672858253763282712130 3 6 (90150088691301) box11395_14_gram37 box11395_14_gram40
private theorem box11395_14_gram36_checked : box11395_14_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram36_run box11395_14_gram36_left_eq box11395_14_gram36_right_eq box11395_14_gram37_checked box11395_14_gram40_checked

private def box11395_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram35_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram41_run0 : Option (Grid 12) := box11395_14_gram41_run0Rows.map Grid.ofRows
private theorem box11395_14_gram41_run0_eq : (box11395_14_gram35_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram41_run0 := by decide +kernel

private theorem box11395_14_gram41_run : box11395_14_gram35_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram41_run0 :=
  box11395_14_gram41_run0_eq

def box11395_14_gram41 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram41_checked : box11395_14_gram41.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram41_run (by decide +kernel)

def box11395_14_gram35 : Tree 12 := .split 1 0x6130 2 3 (55626508387104) box11395_14_gram36 box11395_14_gram41
private theorem box11395_14_gram35_checked : box11395_14_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram35_run box11395_14_gram35_left_eq box11395_14_gram35_right_eq box11395_14_gram36_checked box11395_14_gram41_checked

private theorem box11395_14_gram42_run : box11395_14_gram34_right.bind (run row11395Orientation.signs 0 0x0) = box11395_14_gram34_right :=
  run_from_zero row11395Orientation.signs 0 box11395_14_gram34_right

private def box11395_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram34_right 0 0 2 3 (55626508387104) false).map Grid.toRows)
private def box11395_14_gram42_left : Option (Grid 12) := box11395_14_gram42_leftRows.map Grid.ofRows
private theorem box11395_14_gram42_left_eq : splitChild? row11395Orientation.signs box11395_14_gram34_right 0 0 2 3 (55626508387104) false = box11395_14_gram42_left := by decide +kernel

private def box11395_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram34_right 0 0 2 3 (55626508387104) true).map Grid.toRows)
private def box11395_14_gram42_right : Option (Grid 12) := box11395_14_gram42_rightRows.map Grid.ofRows
private theorem box11395_14_gram42_right_eq : splitChild? row11395Orientation.signs box11395_14_gram34_right 0 0 2 3 (55626508387104) true = box11395_14_gram42_right := by decide +kernel

private def box11395_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram42_left.bind (run row11395Orientation.signs 28 0x32b6b285b5738253b372b362324121304320421032b6b263b372b3624031b286b2638653b3726532b2767285657382537632827140212130))).map Grid.toRows)
private def box11395_14_gram43_run0 : Option (Grid 12) := box11395_14_gram43_run0Rows.map Grid.ofRows
private theorem box11395_14_gram43_run0_eq : (box11395_14_gram42_left.bind (run row11395Orientation.signs 28 0x32b6b285b5738253b372b362324121304320421032b6b263b372b3624031b286b2638653b3726532b2767285657382537632827140212130)) = box11395_14_gram43_run0 := by decide +kernel

private theorem box11395_14_gram43_run : box11395_14_gram42_left.bind (run row11395Orientation.signs 28 0x32b6b285b5738253b372b362324121304320421032b6b263b372b3624031b286b2638653b3726532b2767285657382537632827140212130) = box11395_14_gram43_run0 :=
  box11395_14_gram43_run0_eq

def box11395_14_gram43 : Tree 12 := .close 28 0x32b6b285b5738253b372b362324121304320421032b6b263b372b3624031b286b2638653b3726532b2767285657382537632827140212130
private theorem box11395_14_gram43_checked : box11395_14_gram43.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram43_run (by decide +kernel)

private def box11395_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram42_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_14_gram44_run0 : Option (Grid 12) := box11395_14_gram44_run0Rows.map Grid.ofRows
private theorem box11395_14_gram44_run0_eq : (box11395_14_gram42_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_14_gram44_run0 := by decide +kernel

private theorem box11395_14_gram44_run : box11395_14_gram42_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_14_gram44_run0 :=
  box11395_14_gram44_run0_eq

def box11395_14_gram44 : Tree 12 := .close 3 0x304140212130
private theorem box11395_14_gram44_checked : box11395_14_gram44.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram44_run (by decide +kernel)

def box11395_14_gram42 : Tree 12 := .split 0 0x0 2 3 (55626508387104) box11395_14_gram43 box11395_14_gram44
private theorem box11395_14_gram42_checked : box11395_14_gram42.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram42_run box11395_14_gram42_left_eq box11395_14_gram42_right_eq box11395_14_gram43_checked box11395_14_gram44_checked

def box11395_14_gram34 : Tree 12 := .split 0 0x0 3 6 (107175707698616) box11395_14_gram35 box11395_14_gram42
private theorem box11395_14_gram34_checked : box11395_14_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram34_run box11395_14_gram34_left_eq box11395_14_gram34_right_eq box11395_14_gram35_checked box11395_14_gram42_checked

private def box11395_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram33_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_14_gram45_run0 : Option (Grid 12) := box11395_14_gram45_run0Rows.map Grid.ofRows
private theorem box11395_14_gram45_run0_eq : (box11395_14_gram33_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_14_gram45_run0 := by decide +kernel

private theorem box11395_14_gram45_run : box11395_14_gram33_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_14_gram45_run0 :=
  box11395_14_gram45_run0_eq

def box11395_14_gram45 : Tree 12 := .close 1 0x7230
private theorem box11395_14_gram45_checked : box11395_14_gram45.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram45_run (by decide +kernel)

def box11395_14_gram33 : Tree 12 := .split 0 0x0 2 3 (82474654515499) box11395_14_gram34 box11395_14_gram45
private theorem box11395_14_gram33_checked : box11395_14_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram33_run box11395_14_gram33_left_eq box11395_14_gram33_right_eq box11395_14_gram34_checked box11395_14_gram45_checked

private def box11395_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram32_right.bind (run row11395Orientation.signs 1 0x6183))).map Grid.toRows)
private def box11395_14_gram46_run0 : Option (Grid 12) := box11395_14_gram46_run0Rows.map Grid.ofRows
private theorem box11395_14_gram46_run0_eq : (box11395_14_gram32_right.bind (run row11395Orientation.signs 1 0x6183)) = box11395_14_gram46_run0 := by decide +kernel

private theorem box11395_14_gram46_run : box11395_14_gram32_right.bind (run row11395Orientation.signs 1 0x6183) = box11395_14_gram46_run0 :=
  box11395_14_gram46_run0_eq

private def box11395_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram46_run0 0 0 2 3 (82474654515499) false).map Grid.toRows)
private def box11395_14_gram46_left : Option (Grid 12) := box11395_14_gram46_leftRows.map Grid.ofRows
private theorem box11395_14_gram46_left_eq : splitChild? row11395Orientation.signs box11395_14_gram46_run0 0 0 2 3 (82474654515499) false = box11395_14_gram46_left := by decide +kernel

private def box11395_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram46_run0 0 0 2 3 (82474654515499) true).map Grid.toRows)
private def box11395_14_gram46_right : Option (Grid 12) := box11395_14_gram46_rightRows.map Grid.ofRows
private theorem box11395_14_gram46_right_eq : splitChild? row11395Orientation.signs box11395_14_gram46_run0 0 0 2 3 (82474654515499) true = box11395_14_gram46_right := by decide +kernel

private def box11395_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram46_left.bind (run row11395Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box11395_14_gram47_run0 : Option (Grid 12) := box11395_14_gram47_run0Rows.map Grid.ofRows
private theorem box11395_14_gram47_run0_eq : (box11395_14_gram46_left.bind (run row11395Orientation.signs 2 0x60322130)) = box11395_14_gram47_run0 := by decide +kernel

private theorem box11395_14_gram47_run : box11395_14_gram46_left.bind (run row11395Orientation.signs 2 0x60322130) = box11395_14_gram47_run0 :=
  box11395_14_gram47_run0_eq

private def box11395_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram47_run0 0 0 3 6 (175278183727876) false).map Grid.toRows)
private def box11395_14_gram47_left : Option (Grid 12) := box11395_14_gram47_leftRows.map Grid.ofRows
private theorem box11395_14_gram47_left_eq : splitChild? row11395Orientation.signs box11395_14_gram47_run0 0 0 3 6 (175278183727876) false = box11395_14_gram47_left := by decide +kernel

private def box11395_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_14_gram47_run0 0 0 3 6 (175278183727876) true).map Grid.toRows)
private def box11395_14_gram47_right : Option (Grid 12) := box11395_14_gram47_rightRows.map Grid.ofRows
private theorem box11395_14_gram47_right_eq : splitChild? row11395Orientation.signs box11395_14_gram47_run0 0 0 3 6 (175278183727876) true = box11395_14_gram47_right := by decide +kernel

private def box11395_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram47_left.bind (run row11395Orientation.signs 32 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b276718361835183867381638143658261524381762161305187728571836183518381636453825381436582438182716031613064a876836583718386738163603176306130))).map Grid.toRows)
private def box11395_14_gram48_run0 : Option (Grid 12) := box11395_14_gram48_run0Rows.map Grid.ofRows
private theorem box11395_14_gram48_run0_eq : (box11395_14_gram47_left.bind (run row11395Orientation.signs 32 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b276718361835183867381638143658261524381762161305187728571836183518381636453825381436582438182716031613064a876836583718386738163603176306130)) = box11395_14_gram48_run0 := by decide +kernel

private def box11395_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram48_run0.bind (run row11395Orientation.signs 26 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b27671836183))).map Grid.toRows)
private def box11395_14_gram48_run32 : Option (Grid 12) := box11395_14_gram48_run32Rows.map Grid.ofRows
private theorem box11395_14_gram48_run32_eq : (box11395_14_gram48_run0.bind (run row11395Orientation.signs 26 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b27671836183)) = box11395_14_gram48_run32 := by decide +kernel

private theorem box11395_14_gram48_run : box11395_14_gram47_left.bind (run row11395Orientation.signs 58 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b276718361835183867381638143658261524381762161305187728571836183518381636453825381436582438182716031613064a876836583718386738163603176306130) = box11395_14_gram48_run32 :=
  run_from_eq row11395Orientation.signs 32 26 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b276718361835183867381638143658261524381762161305187728571836183518381636453825381436582438182716031613064a876836583718386738163603176306130 box11395_14_gram48_run0_eq (box11395_14_gram48_run32_eq)

def box11395_14_gram48 : Tree 12 := .close 58 0x5032324150212150213043205187508732b64086718351838163706376b2b372506261528031603140315187b286b276718361835183867381638143658261524381762161305187728571836183518381636453825381436582438182716031613064a876836583718386738163603176306130
private theorem box11395_14_gram48_checked : box11395_14_gram48.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box11395_14_gram48_run (by decide +kernel)

private def box11395_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram47_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_14_gram49_run0 : Option (Grid 12) := box11395_14_gram49_run0Rows.map Grid.ofRows
private theorem box11395_14_gram49_run0_eq : (box11395_14_gram47_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_14_gram49_run0 := by decide +kernel

private theorem box11395_14_gram49_run : box11395_14_gram47_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_14_gram49_run0 :=
  box11395_14_gram49_run0_eq

def box11395_14_gram49 : Tree 12 := .close 1 0x8063
private theorem box11395_14_gram49_checked : box11395_14_gram49.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram49_run (by decide +kernel)

def box11395_14_gram47 : Tree 12 := .split 2 0x60322130 3 6 (175278183727876) box11395_14_gram48 box11395_14_gram49
private theorem box11395_14_gram47_checked : box11395_14_gram47.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box11395_14_gram47_run box11395_14_gram47_left_eq box11395_14_gram47_right_eq box11395_14_gram48_checked box11395_14_gram49_checked

private def box11395_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_14_gram46_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_14_gram50_run0 : Option (Grid 12) := box11395_14_gram50_run0Rows.map Grid.ofRows
private theorem box11395_14_gram50_run0_eq : (box11395_14_gram46_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_14_gram50_run0 := by decide +kernel

private theorem box11395_14_gram50_run : box11395_14_gram46_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_14_gram50_run0 :=
  box11395_14_gram50_run0_eq

def box11395_14_gram50 : Tree 12 := .close 1 0x7230
private theorem box11395_14_gram50_checked : box11395_14_gram50.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11395_14_gram50_run (by decide +kernel)

def box11395_14_gram46 : Tree 12 := .split 1 0x6183 2 3 (82474654515499) box11395_14_gram47 box11395_14_gram50
private theorem box11395_14_gram46_checked : box11395_14_gram46.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram46_run box11395_14_gram46_left_eq box11395_14_gram46_right_eq box11395_14_gram47_checked box11395_14_gram50_checked

def box11395_14_gram32 : Tree 12 := .split 0 0x0 3 6 (141226945713246) box11395_14_gram33 box11395_14_gram46
theorem box11395_14_gram32_checked : box11395_14_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_14_gram32_run box11395_14_gram32_left_eq box11395_14_gram32_right_eq box11395_14_gram33_checked box11395_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
