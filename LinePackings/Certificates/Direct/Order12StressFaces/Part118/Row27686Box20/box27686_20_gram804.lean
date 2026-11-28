module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram804_run : box27686_20_gram803_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram803_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram803_left

private def box27686_20_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram803_left 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram804_left : Option (Grid 12) := box27686_20_gram804_leftRows.map Grid.ofRows
private theorem box27686_20_gram804_left_eq : splitChild? row27686Orientation.signs box27686_20_gram803_left 0 0 1 10 (93128684350646) false = box27686_20_gram804_left := by decide +kernel

private def box27686_20_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram803_left 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram804_right : Option (Grid 12) := box27686_20_gram804_rightRows.map Grid.ofRows
private theorem box27686_20_gram804_right_eq : splitChild? row27686Orientation.signs box27686_20_gram803_left 0 0 1 10 (93128684350646) true = box27686_20_gram804_right := by decide +kernel

private def box27686_20_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram804_left.bind (run row27686Orientation.signs 3 0x87a187a3a371))).map Grid.toRows)
private def box27686_20_gram805_run0 : Option (Grid 12) := box27686_20_gram805_run0Rows.map Grid.ofRows
private theorem box27686_20_gram805_run0_eq : (box27686_20_gram804_left.bind (run row27686Orientation.signs 3 0x87a187a3a371)) = box27686_20_gram805_run0 := by decide +kernel

private theorem box27686_20_gram805_run : box27686_20_gram804_left.bind (run row27686Orientation.signs 3 0x87a187a3a371) = box27686_20_gram805_run0 :=
  box27686_20_gram805_run0_eq

private def box27686_20_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram805_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram805_left : Option (Grid 12) := box27686_20_gram805_leftRows.map Grid.ofRows
private theorem box27686_20_gram805_left_eq : splitChild? row27686Orientation.signs box27686_20_gram805_run0 0 0 3 7 (53227133008841) false = box27686_20_gram805_left := by decide +kernel

private def box27686_20_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram805_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram805_right : Option (Grid 12) := box27686_20_gram805_rightRows.map Grid.ofRows
private theorem box27686_20_gram805_right_eq : splitChild? row27686Orientation.signs box27686_20_gram805_run0 0 0 3 7 (53227133008841) true = box27686_20_gram805_right := by decide +kernel

private def box27686_20_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram805_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b19871948193708391732173807375a143918091903170319810b794719491749783b1839173807387a1b3988193978391733270981091749783981091749783807387a143719830817380737031))).map Grid.toRows)
private def box27686_20_gram806_run0 : Option (Grid 12) := box27686_20_gram806_run0Rows.map Grid.ofRows
private theorem box27686_20_gram806_run0_eq : (box27686_20_gram805_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b19871948193708391732173807375a143918091903170319810b794719491749783b1839173807387a1b3988193978391733270981091749783981091749783807387a143719830817380737031)) = box27686_20_gram806_run0 := by decide +kernel

private def box27686_20_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram806_run0.bind (run row27686Orientation.signs 31 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b198719481937083917321738073))).map Grid.toRows)
private def box27686_20_gram806_run32 : Option (Grid 12) := box27686_20_gram806_run32Rows.map Grid.ofRows
private theorem box27686_20_gram806_run32_eq : (box27686_20_gram806_run0.bind (run row27686Orientation.signs 31 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b198719481937083917321738073)) = box27686_20_gram806_run32 := by decide +kernel

private theorem box27686_20_gram806_run : box27686_20_gram805_left.bind (run row27686Orientation.signs 63 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b19871948193708391732173807375a143918091903170319810b794719491749783b1839173807387a1b3988193978391733270981091749783981091749783807387a143719830817380737031) = box27686_20_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b19871948193708391732173807375a143918091903170319810b794719491749783b1839173807387a1b3988193978391733270981091749783981091749783807387a143719830817380737031 box27686_20_gram806_run0_eq (box27686_20_gram806_run32_eq)

def box27686_20_gram806 : Tree 12 := .close 63 0x52b6b265b284b573b27382735273427387a175a187914391b781b481847153714371874197314231849032709810b398b19871948193708391732173807375a143918091903170319810b794719491749783b1839173807387a1b3988193978391733270981091749783981091749783807387a143719830817380737031
private theorem box27686_20_gram806_checked : box27686_20_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram805_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram806_run (by decide +kernel)

private def box27686_20_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram805_right.bind (run row27686Orientation.signs 29 0x8197817387a1879197317194917481939783917387a198109174819397839173807387a198109174819397839173981091749783983080737031))).map Grid.toRows)
private def box27686_20_gram807_run0 : Option (Grid 12) := box27686_20_gram807_run0Rows.map Grid.ofRows
private theorem box27686_20_gram807_run0_eq : (box27686_20_gram805_right.bind (run row27686Orientation.signs 29 0x8197817387a1879197317194917481939783917387a198109174819397839173807387a198109174819397839173981091749783983080737031)) = box27686_20_gram807_run0 := by decide +kernel

private theorem box27686_20_gram807_run : box27686_20_gram805_right.bind (run row27686Orientation.signs 29 0x8197817387a1879197317194917481939783917387a198109174819397839173807387a198109174819397839173981091749783983080737031) = box27686_20_gram807_run0 :=
  box27686_20_gram807_run0_eq

def box27686_20_gram807 : Tree 12 := .close 29 0x8197817387a1879197317194917481939783917387a198109174819397839173807387a198109174819397839173981091749783983080737031
private theorem box27686_20_gram807_checked : box27686_20_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram805_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram807_run (by decide +kernel)

def box27686_20_gram805 : Tree 12 := .split 3 0x87a187a3a371 3 7 (53227133008841) box27686_20_gram806 box27686_20_gram807
private theorem box27686_20_gram805_checked : box27686_20_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram805_run box27686_20_gram805_left_eq box27686_20_gram805_right_eq box27686_20_gram806_checked box27686_20_gram807_checked

private def box27686_20_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram804_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_20_gram808_run0 : Option (Grid 12) := box27686_20_gram808_run0Rows.map Grid.ofRows
private theorem box27686_20_gram808_run0_eq : (box27686_20_gram804_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_20_gram808_run0 := by decide +kernel

private theorem box27686_20_gram808_run : box27686_20_gram804_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_20_gram808_run0 :=
  box27686_20_gram808_run0_eq

private def box27686_20_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram808_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram808_left : Option (Grid 12) := box27686_20_gram808_leftRows.map Grid.ofRows
private theorem box27686_20_gram808_left_eq : splitChild? row27686Orientation.signs box27686_20_gram808_run0 0 0 3 7 (53227133008841) false = box27686_20_gram808_left := by decide +kernel

private def box27686_20_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram808_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram808_right : Option (Grid 12) := box27686_20_gram808_rightRows.map Grid.ofRows
private theorem box27686_20_gram808_right_eq : splitChild? row27686Orientation.signs box27686_20_gram808_run0 0 0 3 7 (53227133008841) true = box27686_20_gram808_right := by decide +kernel

private def box27686_20_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram808_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_20_gram809_run0 : Option (Grid 12) := box27686_20_gram809_run0Rows.map Grid.ofRows
private theorem box27686_20_gram809_run0_eq : (box27686_20_gram808_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_20_gram809_run0 := by decide +kernel

private theorem box27686_20_gram809_run : box27686_20_gram808_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_20_gram809_run0 :=
  box27686_20_gram809_run0_eq

private def box27686_20_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram809_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram809_left : Option (Grid 12) := box27686_20_gram809_leftRows.map Grid.ofRows
private theorem box27686_20_gram809_left_eq : splitChild? row27686Orientation.signs box27686_20_gram809_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram809_left := by decide +kernel

private def box27686_20_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram809_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram809_right : Option (Grid 12) := box27686_20_gram809_rightRows.map Grid.ofRows
private theorem box27686_20_gram809_right_eq : splitChild? row27686Orientation.signs box27686_20_gram809_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram809_right := by decide +kernel

private def box27686_20_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram809_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b39884a7b794b18491749783807387a1819387419840807384718741423184a091408493527321735371403132709810a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram810_run0 : Option (Grid 12) := box27686_20_gram810_run0Rows.map Grid.ofRows
private theorem box27686_20_gram810_run0_eq : (box27686_20_gram809_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b39884a7b794b18491749783807387a1819387419840807384718741423184a091408493527321735371403132709810a0738073914387a175a1a471a37143717031)) = box27686_20_gram810_run0 := by decide +kernel

private def box27686_20_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram810_run0.bind (run row27686Orientation.signs 24 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b398))).map Grid.toRows)
private def box27686_20_gram810_run32 : Option (Grid 12) := box27686_20_gram810_run32Rows.map Grid.ofRows
private theorem box27686_20_gram810_run32_eq : (box27686_20_gram810_run0.bind (run row27686Orientation.signs 24 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b398)) = box27686_20_gram810_run32 := by decide +kernel

private theorem box27686_20_gram810_run : box27686_20_gram809_left.bind (run row27686Orientation.signs 56 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b39884a7b794b18491749783807387a1819387419840807384718741423184a091408493527321735371403132709810a0738073914387a175a1a471a37143717031) = box27686_20_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b39884a7b794b18491749783807387a1819387419840807384718741423184a091408493527321735371403132709810a0738073914387a175a1a471a37143717031 box27686_20_gram810_run0_eq (box27686_20_gram810_run32_eq)

def box27686_20_gram810 : Tree 12 := .close 56 0x52b6b284b573b2738273b781b4818471b398b19891748193978387a187419840b193819391738091847190319840b39884a7b794b18491749783807387a1819387419840807384718741423184a091408493527321735371403132709810a0738073914387a175a1a471a37143717031
private theorem box27686_20_gram810_checked : box27686_20_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram810_run (by decide +kernel)

private def box27686_20_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram809_right.bind (run row27686Orientation.signs 32 0x8473817387a18173217387a1817387a132108173217387a132108173217387a13210849381732173637287a19840914032108493847381732173807387a1537140313270981081738073914387a175a143717031))).map Grid.toRows)
private def box27686_20_gram811_run0 : Option (Grid 12) := box27686_20_gram811_run0Rows.map Grid.ofRows
private theorem box27686_20_gram811_run0_eq : (box27686_20_gram809_right.bind (run row27686Orientation.signs 32 0x8473817387a18173217387a1817387a132108173217387a132108173217387a13210849381732173637287a19840914032108493847381732173807387a1537140313270981081738073914387a175a143717031)) = box27686_20_gram811_run0 := by decide +kernel

private def box27686_20_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram811_run0.bind (run row27686Orientation.signs 10 0x8473817387a18173217387a1817387a132108173))).map Grid.toRows)
private def box27686_20_gram811_run32 : Option (Grid 12) := box27686_20_gram811_run32Rows.map Grid.ofRows
private theorem box27686_20_gram811_run32_eq : (box27686_20_gram811_run0.bind (run row27686Orientation.signs 10 0x8473817387a18173217387a1817387a132108173)) = box27686_20_gram811_run32 := by decide +kernel

private theorem box27686_20_gram811_run : box27686_20_gram809_right.bind (run row27686Orientation.signs 42 0x8473817387a18173217387a1817387a132108173217387a132108173217387a13210849381732173637287a19840914032108493847381732173807387a1537140313270981081738073914387a175a143717031) = box27686_20_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8473817387a18173217387a1817387a132108173217387a132108173217387a13210849381732173637287a19840914032108493847381732173807387a1537140313270981081738073914387a175a143717031 box27686_20_gram811_run0_eq (box27686_20_gram811_run32_eq)

private def box27686_20_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram811_run32 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram811_left : Option (Grid 12) := box27686_20_gram811_leftRows.map Grid.ofRows
private theorem box27686_20_gram811_left_eq : splitChild? row27686Orientation.signs box27686_20_gram811_run32 0 0 1 10 (104582511931712) false = box27686_20_gram811_left := by decide +kernel

private def box27686_20_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram811_run32 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram811_right : Option (Grid 12) := box27686_20_gram811_rightRows.map Grid.ofRows
private theorem box27686_20_gram811_right_eq : splitChild? row27686Orientation.signs box27686_20_gram811_run32 0 0 1 10 (104582511931712) true = box27686_20_gram811_right := by decide +kernel

private def box27686_20_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram811_left.bind (run row27686Orientation.signs 32 0x98b696a5a97486739573a6536352763287a1967195719731984063b996b8b39886a59174978385735273917381738073a65376536352615287a18471537187419840a983978352738173807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_20_gram812_run0 : Option (Grid 12) := box27686_20_gram812_run0Rows.map Grid.ofRows
private theorem box27686_20_gram812_run0_eq : (box27686_20_gram811_left.bind (run row27686Orientation.signs 32 0x98b696a5a97486739573a6536352763287a1967195719731984063b996b8b39886a59174978385735273917381738073a65376536352615287a18471537187419840a983978352738173807387a175a184a1a471a371)) = box27686_20_gram812_run0 := by decide +kernel

private def box27686_20_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram812_run0.bind (run row27686Orientation.signs 11 0x98b696a5a97486739573a6536352763287a196719571))).map Grid.toRows)
private def box27686_20_gram812_run32 : Option (Grid 12) := box27686_20_gram812_run32Rows.map Grid.ofRows
private theorem box27686_20_gram812_run32_eq : (box27686_20_gram812_run0.bind (run row27686Orientation.signs 11 0x98b696a5a97486739573a6536352763287a196719571)) = box27686_20_gram812_run32 := by decide +kernel

private theorem box27686_20_gram812_run : box27686_20_gram811_left.bind (run row27686Orientation.signs 43 0x98b696a5a97486739573a6536352763287a1967195719731984063b996b8b39886a59174978385735273917381738073a65376536352615287a18471537187419840a983978352738173807387a175a184a1a471a371) = box27686_20_gram812_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696a5a97486739573a6536352763287a1967195719731984063b996b8b39886a59174978385735273917381738073a65376536352615287a18471537187419840a983978352738173807387a175a184a1a471a371 box27686_20_gram812_run0_eq (box27686_20_gram812_run32_eq)

def box27686_20_gram812 : Tree 12 := .close 43 0x98b696a5a97486739573a6536352763287a1967195719731984063b996b8b39886a59174978385735273917381738073a65376536352615287a18471537187419840a983978352738173807387a175a184a1a471a371
private theorem box27686_20_gram812_checked : box27686_20_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram812_run (by decide +kernel)

private def box27686_20_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram811_right.bind (run row27686Orientation.signs 32 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a1967184719731a6218621984061a591749783a27382735273817321738073a6537653635287a184715371a9403210a983527381732173a07387a175a184a1a471a3713210))).map Grid.toRows)
private def box27686_20_gram813_run0 : Option (Grid 12) := box27686_20_gram813_run0Rows.map Grid.ofRows
private theorem box27686_20_gram813_run0_eq : (box27686_20_gram811_right.bind (run row27686Orientation.signs 32 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a1967184719731a6218621984061a591749783a27382735273817321738073a6537653635287a184715371a9403210a983527381732173a07387a175a184a1a471a3713210)) = box27686_20_gram813_run0 := by decide +kernel

private def box27686_20_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram813_run0.bind (run row27686Orientation.signs 32 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a196718471))).map Grid.toRows)
private def box27686_20_gram813_run32 : Option (Grid 12) := box27686_20_gram813_run32Rows.map Grid.ofRows
private theorem box27686_20_gram813_run32_eq : (box27686_20_gram813_run0.bind (run row27686Orientation.signs 32 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a196718471)) = box27686_20_gram813_run32 := by decide +kernel

private def box27686_20_gram813_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram813_run32.bind (run row27686Orientation.signs 6 0x706276917681608196719761))).map Grid.toRows)
private def box27686_20_gram813_run64 : Option (Grid 12) := box27686_20_gram813_run64Rows.map Grid.ofRows
private theorem box27686_20_gram813_run64_eq : (box27686_20_gram813_run32.bind (run row27686Orientation.signs 6 0x706276917681608196719761)) = box27686_20_gram813_run64 := by decide +kernel

private theorem box27686_20_gram813_run : box27686_20_gram811_right.bind (run row27686Orientation.signs 70 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a1967184719731a6218621984061a591749783a27382735273817321738073a6537653635287a184715371a9403210a983527381732173a07387a175a184a1a471a3713210) = box27686_20_gram813_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a1967184719731a6218621984061a591749783a27382735273817321738073a6537653635287a184715371a9403210a983527381732173a07387a175a184a1a471a3713210 box27686_20_gram813_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a196718471 box27686_20_gram813_run32_eq (box27686_20_gram813_run64_eq))

def box27686_20_gram813 : Tree 12 := .close 70 0x706276917681608196719761762186b961a996b861a5a6859174a6938193978387a19671857197318621984086b963b996b8b39861a59174819397838573827380737653635287a1967184719731a6218621984061a591749783a27382735273817321738073a6537653635287a184715371a9403210a983527381732173a07387a175a184a1a471a3713210
private theorem box27686_20_gram813_checked : box27686_20_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram813_run (by decide +kernel)

def box27686_20_gram811 : Tree 12 := .split 42 0x8473817387a18173217387a1817387a132108173217387a132108173217387a13210849381732173637287a19840914032108493847381732173807387a1537140313270981081738073914387a175a143717031 1 10 (104582511931712) box27686_20_gram812 box27686_20_gram813
private theorem box27686_20_gram811_checked : box27686_20_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram811_run box27686_20_gram811_left_eq box27686_20_gram811_right_eq box27686_20_gram812_checked box27686_20_gram813_checked

def box27686_20_gram809 : Tree 12 := .split 2 0x87a3a371 1 7 (-58767201607449) box27686_20_gram810 box27686_20_gram811
private theorem box27686_20_gram809_checked : box27686_20_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram809_run box27686_20_gram809_left_eq box27686_20_gram809_right_eq box27686_20_gram810_checked box27686_20_gram811_checked

private def box27686_20_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram808_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371))).map Grid.toRows)
private def box27686_20_gram814_run0 : Option (Grid 12) := box27686_20_gram814_run0Rows.map Grid.ofRows
private theorem box27686_20_gram814_run0_eq : (box27686_20_gram808_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371)) = box27686_20_gram814_run0 := by decide +kernel

private theorem box27686_20_gram814_run : box27686_20_gram808_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371) = box27686_20_gram814_run0 :=
  box27686_20_gram814_run0_eq

private def box27686_20_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram814_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram814_left : Option (Grid 12) := box27686_20_gram814_leftRows.map Grid.ofRows
private theorem box27686_20_gram814_left_eq : splitChild? row27686Orientation.signs box27686_20_gram814_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram814_left := by decide +kernel

private def box27686_20_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram814_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram814_right : Option (Grid 12) := box27686_20_gram814_rightRows.map Grid.ofRows
private theorem box27686_20_gram814_right_eq : splitChild? row27686Orientation.signs box27686_20_gram814_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram814_right := by decide +kernel

private def box27686_20_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram814_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273917387a18741973191748193978387a1984091408493819321739843847153714231403184a08490327098108493a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram815_run0 : Option (Grid 12) := box27686_20_gram815_run0Rows.map Grid.ofRows
private theorem box27686_20_gram815_run0_eq : (box27686_20_gram814_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273917387a18741973191748193978387a1984091408493819321739843847153714231403184a08490327098108493a0738073914387a175a1a471a37143717031)) = box27686_20_gram815_run0 := by decide +kernel

private def box27686_20_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram815_run0.bind (run row27686Orientation.signs 29 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273))).map Grid.toRows)
private def box27686_20_gram815_run32 : Option (Grid 12) := box27686_20_gram815_run32Rows.map Grid.ofRows
private theorem box27686_20_gram815_run32_eq : (box27686_20_gram815_run0.bind (run row27686Orientation.signs 29 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273)) = box27686_20_gram815_run32 := by decide +kernel

private theorem box27686_20_gram815_run : box27686_20_gram814_left.bind (run row27686Orientation.signs 61 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273917387a18741973191748193978387a1984091408493819321739843847153714231403184a08490327098108493a0738073914387a175a1a471a37143717031) = box27686_20_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273917387a18741973191748193978387a1984091408493819321739843847153714231403184a08490327098108493a0738073914387a175a1a471a37143717031 box27686_20_gram815_run0_eq (box27686_20_gram815_run32_eq)

def box27686_20_gram815 : Tree 12 := .close 61 0x52b6b284b573b2738273527387a1b781b4814281b398b19884a78193b1839873917387a187419731b39884a7b794b18491748193978398738273917387a18741973191748193978387a1984091408493819321739843847153714231403184a08490327098108493a0738073914387a175a1a471a37143717031
private theorem box27686_20_gram815_checked : box27686_20_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram815_run (by decide +kernel)

private def box27686_20_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram814_right.bind (run row27686Orientation.signs 27 0x819398408493637284a09840914084932173807376536372537140313270981087a38473a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram816_run0 : Option (Grid 12) := box27686_20_gram816_run0Rows.map Grid.ofRows
private theorem box27686_20_gram816_run0_eq : (box27686_20_gram814_right.bind (run row27686Orientation.signs 27 0x819398408493637284a09840914084932173807376536372537140313270981087a38473a0738073914387a175a1a471a37143717031)) = box27686_20_gram816_run0 := by decide +kernel

private theorem box27686_20_gram816_run : box27686_20_gram814_right.bind (run row27686Orientation.signs 27 0x819398408493637284a09840914084932173807376536372537140313270981087a38473a0738073914387a175a1a471a37143717031) = box27686_20_gram816_run0 :=
  box27686_20_gram816_run0_eq

private def box27686_20_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram816_run0 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram816_left : Option (Grid 12) := box27686_20_gram816_leftRows.map Grid.ofRows
private theorem box27686_20_gram816_left_eq : splitChild? row27686Orientation.signs box27686_20_gram816_run0 0 0 1 10 (104582511931712) false = box27686_20_gram816_left := by decide +kernel

private def box27686_20_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram816_run0 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram816_right : Option (Grid 12) := box27686_20_gram816_rightRows.map Grid.ofRows
private theorem box27686_20_gram816_right_eq : splitChild? row27686Orientation.signs box27686_20_gram816_run0 0 0 1 10 (104582511931712) true = box27686_20_gram816_right := by decide +kernel

private def box27686_20_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram816_left.bind (run row27686Orientation.signs 32 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b39891748193978352739173807387a184a18621984061a5917481939783827391738073a65376539843635287a184a153719174a98397835273817387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram817_run0 : Option (Grid 12) := box27686_20_gram817_run0Rows.map Grid.ofRows
private theorem box27686_20_gram817_run0_eq : (box27686_20_gram816_left.bind (run row27686Orientation.signs 32 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b39891748193978352739173807387a184a18621984061a5917481939783827391738073a65376539843635287a184a153719174a98397835273817387a175a1a471a371)) = box27686_20_gram817_run0 := by decide +kernel

private def box27686_20_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram817_run0.bind (run row27686Orientation.signs 27 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b3989174))).map Grid.toRows)
private def box27686_20_gram817_run32 : Option (Grid 12) := box27686_20_gram817_run32Rows.map Grid.ofRows
private theorem box27686_20_gram817_run32_eq : (box27686_20_gram817_run0.bind (run row27686Orientation.signs 27 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b3989174)) = box27686_20_gram817_run32 := by decide +kernel

private theorem box27686_20_gram817_run : box27686_20_gram816_left.bind (run row27686Orientation.signs 59 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b39891748193978352739173807387a184a18621984061a5917481939783827391738073a65376539843635287a184a153719174a98397835273817387a175a1a471a371) = box27686_20_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b39891748193978352739173807387a184a18621984061a5917481939783827391738073a65376539843635287a184a153719174a98397835273817387a175a1a471a371 box27686_20_gram817_run0_eq (box27686_20_gram817_run32_eq)

def box27686_20_gram817 : Tree 12 := .close 59 0x409898b696a58675a9749783867395738073a6536352763287a18091a4819671957185718471874197319031984063b996b8b39891748193978352739173807387a184a18621984061a5917481939783827391738073a65376539843635287a184a153719174a98397835273817387a175a1a471a371
private theorem box27686_20_gram817_checked : box27686_20_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram817_run (by decide +kernel)

private def box27686_20_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram816_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273807387a18471903181939173984091749783807387a184a161a58193a6537653635298a3527398405371534184a0a940a983a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram818_run0 : Option (Grid 12) := box27686_20_gram818_run0Rows.map Grid.ofRows
private theorem box27686_20_gram818_run0_eq : (box27686_20_gram816_right.bind (run row27686Orientation.signs 32 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273807387a18471903181939173984091749783807387a184a161a58193a6537653635298a3527398405371534184a0a940a983a073807387a175a154a1a471a371)) = box27686_20_gram818_run0 := by decide +kernel

private def box27686_20_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram818_run0.bind (run row27686Orientation.signs 18 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273))).map Grid.toRows)
private def box27686_20_gram818_run32 : Option (Grid 12) := box27686_20_gram818_run32Rows.map Grid.ofRows
private theorem box27686_20_gram818_run32_eq : (box27686_20_gram818_run0.bind (run row27686Orientation.signs 18 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273)) = box27686_20_gram818_run32 := by decide +kernel

private theorem box27686_20_gram818_run : box27686_20_gram816_right.bind (run row27686Orientation.signs 50 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273807387a18471903181939173984091749783807387a184a161a58193a6537653635298a3527398405371534184a0a940a983a073807387a175a154a1a471a371) = box27686_20_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273807387a18471903181939173984091749783807387a184a161a58193a6537653635298a3527398405371534184a0a940a983a073807387a175a154a1a471a371 box27686_20_gram818_run0_eq (box27686_20_gram818_run32_eq)

def box27686_20_gram818 : Tree 12 := .close 50 0x71969176617591749783763287a19671973163b996b8b398819386219840917497838273807387a18471903181939173984091749783807387a184a161a58193a6537653635298a3527398405371534184a0a940a983a073807387a175a154a1a471a371
private theorem box27686_20_gram818_checked : box27686_20_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram818_run (by decide +kernel)

def box27686_20_gram816 : Tree 12 := .split 27 0x819398408493637284a09840914084932173807376536372537140313270981087a38473a0738073914387a175a1a471a37143717031 1 10 (104582511931712) box27686_20_gram817 box27686_20_gram818
private theorem box27686_20_gram816_checked : box27686_20_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram816_run box27686_20_gram816_left_eq box27686_20_gram816_right_eq box27686_20_gram817_checked box27686_20_gram818_checked

def box27686_20_gram814 : Tree 12 := .split 4 0x403187a3a3714371 1 7 (-58767201607449) box27686_20_gram815 box27686_20_gram816
private theorem box27686_20_gram814_checked : box27686_20_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram814_run box27686_20_gram814_left_eq box27686_20_gram814_right_eq box27686_20_gram815_checked box27686_20_gram816_checked

def box27686_20_gram808 : Tree 12 := .split 3 0x43a7a471a371 3 7 (53227133008841) box27686_20_gram809 box27686_20_gram814
private theorem box27686_20_gram808_checked : box27686_20_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram804_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram808_run box27686_20_gram808_left_eq box27686_20_gram808_right_eq box27686_20_gram809_checked box27686_20_gram814_checked

def box27686_20_gram804 : Tree 12 := .split 0 0x0 1 10 (93128684350646) box27686_20_gram805 box27686_20_gram808
theorem box27686_20_gram804_checked : box27686_20_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram804_run box27686_20_gram804_left_eq box27686_20_gram804_right_eq box27686_20_gram805_checked box27686_20_gram808_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
