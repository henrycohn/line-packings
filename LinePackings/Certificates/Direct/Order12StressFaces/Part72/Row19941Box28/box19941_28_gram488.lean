module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram488_run : box19941_28_gram456_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram456_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram456_right

private def box19941_28_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_right 0 0 3 11 (-79922992750435) false).map Grid.toRows)
private def box19941_28_gram488_left : Option (Grid 12) := box19941_28_gram488_leftRows.map Grid.ofRows
private theorem box19941_28_gram488_left_eq : splitChild? row19941Orientation.signs box19941_28_gram456_right 0 0 3 11 (-79922992750435) false = box19941_28_gram488_left := by decide +kernel

private def box19941_28_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_right 0 0 3 11 (-79922992750435) true).map Grid.toRows)
private def box19941_28_gram488_right : Option (Grid 12) := box19941_28_gram488_rightRows.map Grid.ofRows
private theorem box19941_28_gram488_right_eq : splitChild? row19941Orientation.signs box19941_28_gram456_right 0 0 3 11 (-79922992750435) true = box19941_28_gram488_right := by decide +kernel

private def box19941_28_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram488_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_28_gram489_run0 : Option (Grid 12) := box19941_28_gram489_run0Rows.map Grid.ofRows
private theorem box19941_28_gram489_run0_eq : (box19941_28_gram488_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_28_gram489_run0 := by decide +kernel

private theorem box19941_28_gram489_run : box19941_28_gram488_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_28_gram489_run0 :=
  box19941_28_gram489_run0_eq

private def box19941_28_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram489_run0 0 0 4 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram489_left : Option (Grid 12) := box19941_28_gram489_leftRows.map Grid.ofRows
private theorem box19941_28_gram489_left_eq : splitChild? row19941Orientation.signs box19941_28_gram489_run0 0 0 4 11 (164053118406456) false = box19941_28_gram489_left := by decide +kernel

private def box19941_28_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram489_run0 0 0 4 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram489_right : Option (Grid 12) := box19941_28_gram489_rightRows.map Grid.ofRows
private theorem box19941_28_gram489_right_eq : splitChild? row19941Orientation.signs box19941_28_gram489_run0 0 0 4 11 (164053118406456) true = box19941_28_gram489_right := by decide +kernel

private def box19941_28_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram489_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba))).map Grid.toRows)
private def box19941_28_gram490_run0 : Option (Grid 12) := box19941_28_gram490_run0Rows.map Grid.ofRows
private theorem box19941_28_gram490_run0_eq : (box19941_28_gram489_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba)) = box19941_28_gram490_run0 := by decide +kernel

private theorem box19941_28_gram490_run : box19941_28_gram489_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba) = box19941_28_gram490_run0 :=
  box19941_28_gram490_run0_eq

private def box19941_28_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram490_run0 0 0 1 11 (150231356886988) false).map Grid.toRows)
private def box19941_28_gram490_left : Option (Grid 12) := box19941_28_gram490_leftRows.map Grid.ofRows
private theorem box19941_28_gram490_left_eq : splitChild? row19941Orientation.signs box19941_28_gram490_run0 0 0 1 11 (150231356886988) false = box19941_28_gram490_left := by decide +kernel

private def box19941_28_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram490_run0 0 0 1 11 (150231356886988) true).map Grid.toRows)
private def box19941_28_gram490_right : Option (Grid 12) := box19941_28_gram490_rightRows.map Grid.ofRows
private theorem box19941_28_gram490_right_eq : splitChild? row19941Orientation.signs box19941_28_gram490_run0 0 0 1 11 (150231356886988) true = box19941_28_gram490_right := by decide +kernel

private def box19941_28_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram490_left.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b0648061808073869184914391708193718741904184b081b986a7879461949174807370818471874184b087949184a674807370818471874193b864a797b48794b9748471874184b074ba81b343b1b051b731b031))).map Grid.toRows)
private def box19941_28_gram491_run0 : Option (Grid 12) := box19941_28_gram491_run0Rows.map Grid.ofRows
private theorem box19941_28_gram491_run0_eq : (box19941_28_gram490_left.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b0648061808073869184914391708193718741904184b081b986a7879461949174807370818471874184b087949184a674807370818471874193b864a797b48794b9748471874184b074ba81b343b1b051b731b031)) = box19941_28_gram491_run0 := by decide +kernel

private def box19941_28_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram491_run0.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b06480618080738691849143917081937187419041))).map Grid.toRows)
private def box19941_28_gram491_run32 : Option (Grid 12) := box19941_28_gram491_run32Rows.map Grid.ofRows
private theorem box19941_28_gram491_run32_eq : (box19941_28_gram491_run0.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b06480618080738691849143917081937187419041)) = box19941_28_gram491_run32 := by decide +kernel

private def box19941_28_gram491_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram491_run32.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b98794618491748073))).map Grid.toRows)
private def box19941_28_gram491_run64 : Option (Grid 12) := box19941_28_gram491_run64Rows.map Grid.ofRows
private theorem box19941_28_gram491_run64_eq : (box19941_28_gram491_run32.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b98794618491748073)) = box19941_28_gram491_run64 := by decide +kernel

private def box19941_28_gram491_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram491_run64.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b09740))).map Grid.toRows)
private def box19941_28_gram491_run96 : Option (Grid 12) := box19941_28_gram491_run96Rows.map Grid.ofRows
private theorem box19941_28_gram491_run96_eq : (box19941_28_gram491_run64.bind (run row19941Orientation.signs 32 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b09740)) = box19941_28_gram491_run96 := by decide +kernel

private def box19941_28_gram491_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram491_run96.bind (run row19941Orientation.signs 1 0x7192))).map Grid.toRows)
private def box19941_28_gram491_run128 : Option (Grid 12) := box19941_28_gram491_run128Rows.map Grid.ofRows
private theorem box19941_28_gram491_run128_eq : (box19941_28_gram491_run96.bind (run row19941Orientation.signs 1 0x7192)) = box19941_28_gram491_run128 := by decide +kernel

private theorem box19941_28_gram491_run : box19941_28_gram490_left.bind (run row19941Orientation.signs 129 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b0648061808073869184914391708193718741904184b081b986a7879461949174807370818471874184b087949184a674807370818471874193b864a797b48794b9748471874184b074ba81b343b1b051b731b031) = box19941_28_gram491_run128 :=
  run_from_eq row19941Orientation.signs 32 97 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b0648061808073869184914391708193718741904184b081b986a7879461949174807370818471874184b087949184a674807370818471874193b864a797b48794b9748471874184b074ba81b343b1b051b731b031 box19941_28_gram491_run0_eq (run_from_eq row19941Orientation.signs 32 65 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b06480618080738691849143917081937187419041 box19941_28_gram491_run32_eq (run_from_eq row19941Orientation.signs 32 33 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b98794618491748073 box19941_28_gram491_run64_eq (run_from_eq row19941Orientation.signs 32 1 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b09740 box19941_28_gram491_run96_eq (box19941_28_gram491_run128_eq))))

def box19941_28_gram491 : Tree 12 := .close 129 0x719271327291926197219740724072307130213061203210429621967094609461849174907490626152605265328691849163916481923142314031502184b097402130321081b993b82196618460849174907480739062615265328691849163914391b9816481608184718741b34197319231403184b081b987946184917480736152653286916391439187419731b03184b0648093b8879461846152653286916391b0816571b341403184b0648061808073869184914391708193718741904184b081b986a7879461949174807370818471874184b087949184a674807370818471874193b864a797b48794b9748471874184b074ba81b343b1b051b731b031
private theorem box19941_28_gram491_checked : box19941_28_gram491.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram490_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram491_run (by decide +kernel)

private def box19941_28_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram490_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram492_run0 : Option (Grid 12) := box19941_28_gram492_run0Rows.map Grid.ofRows
private theorem box19941_28_gram492_run0_eq : (box19941_28_gram490_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram492_run0 := by decide +kernel

private theorem box19941_28_gram492_run : box19941_28_gram490_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram492_run0 :=
  box19941_28_gram492_run0_eq

def box19941_28_gram492 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram492_checked : box19941_28_gram492.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram490_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram492_run (by decide +kernel)

def box19941_28_gram490 : Tree 12 := .split 4 0x879484b9b97474ba 1 11 (150231356886988) box19941_28_gram491 box19941_28_gram492
private theorem box19941_28_gram490_checked : box19941_28_gram490.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram489_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram490_run box19941_28_gram490_left_eq box19941_28_gram490_right_eq box19941_28_gram491_checked box19941_28_gram492_checked

private def box19941_28_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram489_right.bind (run row19941Orientation.signs 1 0x97b4))).map Grid.toRows)
private def box19941_28_gram493_run0 : Option (Grid 12) := box19941_28_gram493_run0Rows.map Grid.ofRows
private theorem box19941_28_gram493_run0_eq : (box19941_28_gram489_right.bind (run row19941Orientation.signs 1 0x97b4)) = box19941_28_gram493_run0 := by decide +kernel

private theorem box19941_28_gram493_run : box19941_28_gram489_right.bind (run row19941Orientation.signs 1 0x97b4) = box19941_28_gram493_run0 :=
  box19941_28_gram493_run0_eq

def box19941_28_gram493 : Tree 12 := .close 1 0x97b4
private theorem box19941_28_gram493_checked : box19941_28_gram493.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram489_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram493_run (by decide +kernel)

def box19941_28_gram489 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (164053118406456) box19941_28_gram490 box19941_28_gram493
private theorem box19941_28_gram489_checked : box19941_28_gram489.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram488_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram489_run box19941_28_gram489_left_eq box19941_28_gram489_right_eq box19941_28_gram490_checked box19941_28_gram493_checked

private def box19941_28_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram488_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_28_gram494_run0 : Option (Grid 12) := box19941_28_gram494_run0Rows.map Grid.ofRows
private theorem box19941_28_gram494_run0_eq : (box19941_28_gram488_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_28_gram494_run0 := by decide +kernel

private theorem box19941_28_gram494_run : box19941_28_gram488_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_28_gram494_run0 :=
  box19941_28_gram494_run0_eq

private def box19941_28_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram494_run0 0 0 1 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram494_left : Option (Grid 12) := box19941_28_gram494_leftRows.map Grid.ofRows
private theorem box19941_28_gram494_left_eq : splitChild? row19941Orientation.signs box19941_28_gram494_run0 0 0 1 11 (164053118406456) false = box19941_28_gram494_left := by decide +kernel

private def box19941_28_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram494_run0 0 0 1 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram494_right : Option (Grid 12) := box19941_28_gram494_rightRows.map Grid.ofRows
private theorem box19941_28_gram494_right_eq : splitChild? row19941Orientation.signs box19941_28_gram494_run0 0 0 1 11 (164053118406456) true = box19941_28_gram494_right := by decide +kernel

private def box19941_28_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram494_left.bind (run row19941Orientation.signs 2 0x84b0b051))).map Grid.toRows)
private def box19941_28_gram495_run0 : Option (Grid 12) := box19941_28_gram495_run0Rows.map Grid.ofRows
private theorem box19941_28_gram495_run0_eq : (box19941_28_gram494_left.bind (run row19941Orientation.signs 2 0x84b0b051)) = box19941_28_gram495_run0 := by decide +kernel

private theorem box19941_28_gram495_run : box19941_28_gram494_left.bind (run row19941Orientation.signs 2 0x84b0b051) = box19941_28_gram495_run0 :=
  box19941_28_gram495_run0_eq

private def box19941_28_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram495_run0 0 0 4 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram495_left : Option (Grid 12) := box19941_28_gram495_leftRows.map Grid.ofRows
private theorem box19941_28_gram495_left_eq : splitChild? row19941Orientation.signs box19941_28_gram495_run0 0 0 4 11 (164053118406456) false = box19941_28_gram495_left := by decide +kernel

private def box19941_28_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram495_run0 0 0 4 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram495_right : Option (Grid 12) := box19941_28_gram495_rightRows.map Grid.ofRows
private theorem box19941_28_gram495_right_eq : splitChild? row19941Orientation.signs box19941_28_gram495_run0 0 0 4 11 (164053118406456) true = box19941_28_gram495_right := by decide +kernel

private theorem box19941_28_gram496_run : box19941_28_gram495_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram495_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram495_left

private def box19941_28_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram495_left 0 0 3 11 (-54350677504573) false).map Grid.toRows)
private def box19941_28_gram496_left : Option (Grid 12) := box19941_28_gram496_leftRows.map Grid.ofRows
private theorem box19941_28_gram496_left_eq : splitChild? row19941Orientation.signs box19941_28_gram495_left 0 0 3 11 (-54350677504573) false = box19941_28_gram496_left := by decide +kernel

private def box19941_28_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram495_left 0 0 3 11 (-54350677504573) true).map Grid.toRows)
private def box19941_28_gram496_right : Option (Grid 12) := box19941_28_gram496_rightRows.map Grid.ofRows
private theorem box19941_28_gram496_right_eq : splitChild? row19941Orientation.signs box19941_28_gram495_left 0 0 3 11 (-54350677504573) true = box19941_28_gram496_right := by decide +kernel

private def box19941_28_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram496_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_28_gram497_run0 : Option (Grid 12) := box19941_28_gram497_run0Rows.map Grid.ofRows
private theorem box19941_28_gram497_run0_eq : (box19941_28_gram496_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_28_gram497_run0 := by decide +kernel

private theorem box19941_28_gram497_run : box19941_28_gram496_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_28_gram497_run0 :=
  box19941_28_gram497_run0_eq

private def box19941_28_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram497_run0 0 0 1 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram497_left : Option (Grid 12) := box19941_28_gram497_leftRows.map Grid.ofRows
private theorem box19941_28_gram497_left_eq : splitChild? row19941Orientation.signs box19941_28_gram497_run0 0 0 1 11 (141507325715165) false = box19941_28_gram497_left := by decide +kernel

private def box19941_28_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram497_run0 0 0 1 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram497_right : Option (Grid 12) := box19941_28_gram497_rightRows.map Grid.ofRows
private theorem box19941_28_gram497_right_eq : splitChild? row19941Orientation.signs box19941_28_gram497_run0 0 0 1 11 (141507325715165) true = box19941_28_gram497_right := by decide +kernel

private def box19941_28_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram497_left.bind (run row19941Orientation.signs 32 0x41baa19661b5a1b46194a9749174a6b3b632653263916481973174ba93b8a3b7b6a786a7a6977194b974a974917497839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174bab730b051b731))).map Grid.toRows)
private def box19941_28_gram498_run0 : Option (Grid 12) := box19941_28_gram498_run0Rows.map Grid.ofRows
private theorem box19941_28_gram498_run0_eq : (box19941_28_gram497_left.bind (run row19941Orientation.signs 32 0x41baa19661b5a1b46194a9749174a6b3b632653263916481973174ba93b8a3b7b6a786a7a6977194b974a974917497839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174bab730b051b731)) = box19941_28_gram498_run0 := by decide +kernel

private def box19941_28_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram498_run0.bind (run row19941Orientation.signs 11 0x41baa19661b5a1b46194a9749174a6b3b63265326391))).map Grid.toRows)
private def box19941_28_gram498_run32 : Option (Grid 12) := box19941_28_gram498_run32Rows.map Grid.ofRows
private theorem box19941_28_gram498_run32_eq : (box19941_28_gram498_run0.bind (run row19941Orientation.signs 11 0x41baa19661b5a1b46194a9749174a6b3b63265326391)) = box19941_28_gram498_run32 := by decide +kernel

private theorem box19941_28_gram498_run : box19941_28_gram497_left.bind (run row19941Orientation.signs 43 0x41baa19661b5a1b46194a9749174a6b3b632653263916481973174ba93b8a3b7b6a786a7a6977194b974a974917497839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174bab730b051b731) = box19941_28_gram498_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x41baa19661b5a1b46194a9749174a6b3b632653263916481973174ba93b8a3b7b6a786a7a6977194b974a974917497839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174bab730b051b731 box19941_28_gram498_run0_eq (box19941_28_gram498_run32_eq)

def box19941_28_gram498 : Tree 12 := .close 43 0x41baa19661b5a1b46194a9749174a6b3b632653263916481973174ba93b8a3b7b6a786a7a6977194b974a974917497839173615361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174bab730b051b731
private theorem box19941_28_gram498_checked : box19941_28_gram498.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram497_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram498_run (by decide +kernel)

private def box19941_28_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram497_right.bind (run row19941Orientation.signs 32 0xb362b2512130321063b8b6a72196b79461949174a6b391736152b632653292b16391b981648186718471973184b093b891b8b6a764a78794b974b674a674917461836152653297816381b081873174baa3b7918481b3b051b731))).map Grid.toRows)
private def box19941_28_gram499_run0 : Option (Grid 12) := box19941_28_gram499_run0Rows.map Grid.ofRows
private theorem box19941_28_gram499_run0_eq : (box19941_28_gram497_right.bind (run row19941Orientation.signs 32 0xb362b2512130321063b8b6a72196b79461949174a6b391736152b632653292b16391b981648186718471973184b093b891b8b6a764a78794b974b674a674917461836152653297816381b081873174baa3b7918481b3b051b731)) = box19941_28_gram499_run0 := by decide +kernel

private def box19941_28_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram499_run0.bind (run row19941Orientation.signs 13 0xb362b2512130321063b8b6a72196b79461949174a6b391736152))).map Grid.toRows)
private def box19941_28_gram499_run32 : Option (Grid 12) := box19941_28_gram499_run32Rows.map Grid.ofRows
private theorem box19941_28_gram499_run32_eq : (box19941_28_gram499_run0.bind (run row19941Orientation.signs 13 0xb362b2512130321063b8b6a72196b79461949174a6b391736152)) = box19941_28_gram499_run32 := by decide +kernel

private theorem box19941_28_gram499_run : box19941_28_gram497_right.bind (run row19941Orientation.signs 45 0xb362b2512130321063b8b6a72196b79461949174a6b391736152b632653292b16391b981648186718471973184b093b891b8b6a764a78794b974b674a674917461836152653297816381b081873174baa3b7918481b3b051b731) = box19941_28_gram499_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb362b2512130321063b8b6a72196b79461949174a6b391736152b632653292b16391b981648186718471973184b093b891b8b6a764a78794b974b674a674917461836152653297816381b081873174baa3b7918481b3b051b731 box19941_28_gram499_run0_eq (box19941_28_gram499_run32_eq)

def box19941_28_gram499 : Tree 12 := .close 45 0xb362b2512130321063b8b6a72196b79461949174a6b391736152b632653292b16391b981648186718471973184b093b891b8b6a764a78794b974b674a674917461836152653297816381b081873174baa3b7918481b3b051b731
private theorem box19941_28_gram499_checked : box19941_28_gram499.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram497_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram499_run (by decide +kernel)

def box19941_28_gram497 : Tree 12 := .split 2 0x708181b3 1 11 (141507325715165) box19941_28_gram498 box19941_28_gram499
private theorem box19941_28_gram497_checked : box19941_28_gram497.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram496_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram497_run box19941_28_gram497_left_eq box19941_28_gram497_right_eq box19941_28_gram498_checked box19941_28_gram499_checked

private def box19941_28_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram496_right.bind (run row19941Orientation.signs 17 0x607363b260b2b671b730b683b25363b27081b671b72132b087b381b3b683b083b253))).map Grid.toRows)
private def box19941_28_gram500_run0 : Option (Grid 12) := box19941_28_gram500_run0Rows.map Grid.ofRows
private theorem box19941_28_gram500_run0_eq : (box19941_28_gram496_right.bind (run row19941Orientation.signs 17 0x607363b260b2b671b730b683b25363b27081b671b72132b087b381b3b683b083b253)) = box19941_28_gram500_run0 := by decide +kernel

private theorem box19941_28_gram500_run : box19941_28_gram496_right.bind (run row19941Orientation.signs 17 0x607363b260b2b671b730b683b25363b27081b671b72132b087b381b3b683b083b253) = box19941_28_gram500_run0 :=
  box19941_28_gram500_run0_eq

def box19941_28_gram500 : Tree 12 := .close 17 0x607363b260b2b671b730b683b25363b27081b671b72132b087b381b3b683b083b253
private theorem box19941_28_gram500_checked : box19941_28_gram500.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram496_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram500_run (by decide +kernel)

def box19941_28_gram496 : Tree 12 := .split 0 0x0 3 11 (-54350677504573) box19941_28_gram497 box19941_28_gram500
private theorem box19941_28_gram496_checked : box19941_28_gram496.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram495_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram496_run box19941_28_gram496_left_eq box19941_28_gram496_right_eq box19941_28_gram497_checked box19941_28_gram500_checked

private def box19941_28_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram495_right.bind (run row19941Orientation.signs 32 0x63ba63b8a3b7b796b386b7a497b3b653a643653274ba74b964b993b863b8b796b386b98497b3b63284b963b993b8b984b652653284b963b993b8b98484b943b8b694b98484b0))).map Grid.toRows)
private def box19941_28_gram501_run0 : Option (Grid 12) := box19941_28_gram501_run0Rows.map Grid.ofRows
private theorem box19941_28_gram501_run0_eq : (box19941_28_gram495_right.bind (run row19941Orientation.signs 32 0x63ba63b8a3b7b796b386b7a497b3b653a643653274ba74b964b993b863b8b796b386b98497b3b63284b963b993b8b984b652653284b963b993b8b98484b943b8b694b98484b0)) = box19941_28_gram501_run0 := by decide +kernel

private def box19941_28_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram501_run0.bind (run row19941Orientation.signs 3 0x63ba63b8a3b7))).map Grid.toRows)
private def box19941_28_gram501_run32 : Option (Grid 12) := box19941_28_gram501_run32Rows.map Grid.ofRows
private theorem box19941_28_gram501_run32_eq : (box19941_28_gram501_run0.bind (run row19941Orientation.signs 3 0x63ba63b8a3b7)) = box19941_28_gram501_run32 := by decide +kernel

private theorem box19941_28_gram501_run : box19941_28_gram495_right.bind (run row19941Orientation.signs 35 0x63ba63b8a3b7b796b386b7a497b3b653a643653274ba74b964b993b863b8b796b386b98497b3b63284b963b993b8b984b652653284b963b993b8b98484b943b8b694b98484b0) = box19941_28_gram501_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x63ba63b8a3b7b796b386b7a497b3b653a643653274ba74b964b993b863b8b796b386b98497b3b63284b963b993b8b984b652653284b963b993b8b98484b943b8b694b98484b0 box19941_28_gram501_run0_eq (box19941_28_gram501_run32_eq)

def box19941_28_gram501 : Tree 12 := .close 35 0x63ba63b8a3b7b796b386b7a497b3b653a643653274ba74b964b993b863b8b796b386b98497b3b63284b963b993b8b984b652653284b963b993b8b98484b943b8b694b98484b0
private theorem box19941_28_gram501_checked : box19941_28_gram501.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram495_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram501_run (by decide +kernel)

def box19941_28_gram495 : Tree 12 := .split 2 0x84b0b051 4 11 (164053118406456) box19941_28_gram496 box19941_28_gram501
private theorem box19941_28_gram495_checked : box19941_28_gram495.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram494_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram495_run box19941_28_gram495_left_eq box19941_28_gram495_right_eq box19941_28_gram496_checked box19941_28_gram501_checked

private def box19941_28_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram494_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_28_gram502_run0 : Option (Grid 12) := box19941_28_gram502_run0Rows.map Grid.ofRows
private theorem box19941_28_gram502_run0_eq : (box19941_28_gram494_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_28_gram502_run0 := by decide +kernel

private theorem box19941_28_gram502_run : box19941_28_gram494_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_28_gram502_run0 :=
  box19941_28_gram502_run0_eq

def box19941_28_gram502 : Tree 12 := .close 1 0xb081
private theorem box19941_28_gram502_checked : box19941_28_gram502.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram494_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram502_run (by decide +kernel)

def box19941_28_gram494 : Tree 12 := .split 2 0xb083b253 1 11 (164053118406456) box19941_28_gram495 box19941_28_gram502
private theorem box19941_28_gram494_checked : box19941_28_gram494.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram488_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram494_run box19941_28_gram494_left_eq box19941_28_gram494_right_eq box19941_28_gram495_checked box19941_28_gram502_checked

def box19941_28_gram488 : Tree 12 := .split 0 0x0 3 11 (-79922992750435) box19941_28_gram489 box19941_28_gram494
theorem box19941_28_gram488_checked : box19941_28_gram488.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram456_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram488_run box19941_28_gram488_left_eq box19941_28_gram488_right_eq box19941_28_gram489_checked box19941_28_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
