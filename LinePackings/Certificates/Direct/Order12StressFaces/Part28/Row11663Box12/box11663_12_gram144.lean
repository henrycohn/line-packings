module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram28_right.bind (run row11663Orientation.signs 7 0x908396b893b66083b863a3b763b7))).map Grid.toRows)
private def box11663_12_gram144_run0 : Option (Grid 12) := box11663_12_gram144_run0Rows.map Grid.ofRows
private theorem box11663_12_gram144_run0_eq : (box11663_12_gram28_right.bind (run row11663Orientation.signs 7 0x908396b893b66083b863a3b763b7)) = box11663_12_gram144_run0 := by decide +kernel

private theorem box11663_12_gram144_run : box11663_12_gram28_right.bind (run row11663Orientation.signs 7 0x908396b893b66083b863a3b763b7) = box11663_12_gram144_run0 :=
  box11663_12_gram144_run0_eq

private def box11663_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram144_run0 0 0 0 11 (138796424582922) false).map Grid.toRows)
private def box11663_12_gram144_left : Option (Grid 12) := box11663_12_gram144_leftRows.map Grid.ofRows
private theorem box11663_12_gram144_left_eq : splitChild? row11663Orientation.signs box11663_12_gram144_run0 0 0 0 11 (138796424582922) false = box11663_12_gram144_left := by decide +kernel

private def box11663_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram144_run0 0 0 0 11 (138796424582922) true).map Grid.toRows)
private def box11663_12_gram144_right : Option (Grid 12) := box11663_12_gram144_rightRows.map Grid.ofRows
private theorem box11663_12_gram144_right_eq : splitChild? row11663Orientation.signs box11663_12_gram144_run0 0 0 0 11 (138796424582922) true = box11663_12_gram144_right := by decide +kernel

private def box11663_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram144_left.bind (run row11663Orientation.signs 32 0x96b86098b863b06390636032b360326064b96098906360323260609890b69386b06360323260609890b69083b06360323260609893b690b66032326096b8609890b6b863b380))).map Grid.toRows)
private def box11663_12_gram145_run0 : Option (Grid 12) := box11663_12_gram145_run0Rows.map Grid.ofRows
private theorem box11663_12_gram145_run0_eq : (box11663_12_gram144_left.bind (run row11663Orientation.signs 32 0x96b86098b863b06390636032b360326064b96098906360323260609890b69386b06360323260609890b69083b06360323260609893b690b66032326096b8609890b6b863b380)) = box11663_12_gram145_run0 := by decide +kernel

private def box11663_12_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram145_run0.bind (run row11663Orientation.signs 3 0x96b86098b863))).map Grid.toRows)
private def box11663_12_gram145_run32 : Option (Grid 12) := box11663_12_gram145_run32Rows.map Grid.ofRows
private theorem box11663_12_gram145_run32_eq : (box11663_12_gram145_run0.bind (run row11663Orientation.signs 3 0x96b86098b863)) = box11663_12_gram145_run32 := by decide +kernel

private theorem box11663_12_gram145_run : box11663_12_gram144_left.bind (run row11663Orientation.signs 35 0x96b86098b863b06390636032b360326064b96098906360323260609890b69386b06360323260609890b69083b06360323260609893b690b66032326096b8609890b6b863b380) = box11663_12_gram145_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x96b86098b863b06390636032b360326064b96098906360323260609890b69386b06360323260609890b69083b06360323260609893b690b66032326096b8609890b6b863b380 box11663_12_gram145_run0_eq (box11663_12_gram145_run32_eq)

private def box11663_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram145_run32 0 0 8 11 (-59836491450441) false).map Grid.toRows)
private def box11663_12_gram145_left : Option (Grid 12) := box11663_12_gram145_leftRows.map Grid.ofRows
private theorem box11663_12_gram145_left_eq : splitChild? row11663Orientation.signs box11663_12_gram145_run32 0 0 8 11 (-59836491450441) false = box11663_12_gram145_left := by decide +kernel

private def box11663_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram145_run32 0 0 8 11 (-59836491450441) true).map Grid.toRows)
private def box11663_12_gram145_right : Option (Grid 12) := box11663_12_gram145_rightRows.map Grid.ofRows
private theorem box11663_12_gram145_right_eq : splitChild? row11663Orientation.signs box11663_12_gram145_run32 0 0 8 11 (-59836491450441) true = box11663_12_gram145_right := by decide +kernel

private def box11663_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram145_left.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b69386b37687b376b370b390838073b8636032326096b8609893b690b6b37687b370b3b863603276b0326096b8609890b6b38670b3b083b86370636032b3803260))).map Grid.toRows)
private def box11663_12_gram146_run0 : Option (Grid 12) := box11663_12_gram146_run0Rows.map Grid.ofRows
private theorem box11663_12_gram146_run0_eq : (box11663_12_gram145_left.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b69386b37687b376b370b390838073b8636032326096b8609893b690b6b37687b370b3b863603276b0326096b8609890b6b38670b3b083b86370636032b3803260)) = box11663_12_gram146_run0 := by decide +kernel

private def box11663_12_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram146_run0.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b6))).map Grid.toRows)
private def box11663_12_gram146_run32 : Option (Grid 12) := box11663_12_gram146_run32Rows.map Grid.ofRows
private theorem box11663_12_gram146_run32_eq : (box11663_12_gram146_run0.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b6)) = box11663_12_gram146_run32 := by decide +kernel

private def box11663_12_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram146_run32.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a073807374639263706360324361))).map Grid.toRows)
private def box11663_12_gram146_run64 : Option (Grid 12) := box11663_12_gram146_run64Rows.map Grid.ofRows
private theorem box11663_12_gram146_run64_eq : (box11663_12_gram146_run32.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a073807374639263706360324361)) = box11663_12_gram146_run64 := by decide +kernel

private def box11663_12_gram146_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram146_run64.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493))).map Grid.toRows)
private def box11663_12_gram146_run96 : Option (Grid 12) := box11663_12_gram146_run96Rows.map Grid.ofRows
private theorem box11663_12_gram146_run96_eq : (box11663_12_gram146_run64.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493)) = box11663_12_gram146_run96 := by decide +kernel

private def box11663_12_gram146_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram146_run96.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b6))).map Grid.toRows)
private def box11663_12_gram146_run128 : Option (Grid 12) := box11663_12_gram146_run128Rows.map Grid.ofRows
private theorem box11663_12_gram146_run128_eq : (box11663_12_gram146_run96.bind (run row11663Orientation.signs 32 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b6)) = box11663_12_gram146_run128 := by decide +kernel

private def box11663_12_gram146_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram146_run128.bind (run row11663Orientation.signs 8 0xa054a483a073706340636043a4525042))).map Grid.toRows)
private def box11663_12_gram146_run160 : Option (Grid 12) := box11663_12_gram146_run160Rows.map Grid.ofRows
private theorem box11663_12_gram146_run160_eq : (box11663_12_gram146_run128.bind (run row11663Orientation.signs 8 0xa054a483a073706340636043a4525042)) = box11663_12_gram146_run160 := by decide +kernel

private theorem box11663_12_gram146_run : box11663_12_gram145_left.bind (run row11663Orientation.signs 168 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b69386b37687b376b370b390838073b8636032326096b8609893b690b6b37687b370b3b863603276b0326096b8609890b6b38670b3b083b86370636032b3803260) = box11663_12_gram146_run160 :=
  run_from_eq row11663Orientation.signs 32 136 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b69386b37687b376b370b390838073b8636032326096b8609893b690b6b37687b370b3b863603276b0326096b8609890b6b38670b3b083b86370636032b3803260 box11663_12_gram146_run0_eq (run_from_eq row11663Orientation.signs 32 104 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b6 box11663_12_gram146_run32_eq (run_from_eq row11663Orientation.signs 32 72 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a073807374639263706360324361 box11663_12_gram146_run64_eq (run_from_eq row11663Orientation.signs 32 40 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493 box11663_12_gram146_run96_eq (run_from_eq row11663Orientation.signs 32 8 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b6 box11663_12_gram146_run128_eq (box11663_12_gram146_run160_eq)))))

def box11663_12_gram146 : Tree 12 := .close 168 0xa054a483a073706340636043a452504260324031a29092403240431084b964b9a3b892b690b642a5b463b263426340636043a0926032a271a0719041403132b0a4902170b2607260b4304310609892b690b6b37676b370b36493a1838073b26372637163216370634063a0926032a0719041403132b0431096b86198609892b690b6b37687b376b381b361b370b36493b863b2637163406360324361403132b06170b260b1306198609893b690b69386b376407676b381b370b36493a293a1839083a07380737463926370636032436132b06170b260b13096b8a3b86198609893b692b690b69386b37687b376b381b370b3649390838073b863706360324391b2603260b130913096b8609893b690b69386b37687b376b370b390838073b8636032326096b8609893b690b6b37687b370b3b863603276b0326096b8609890b6b38670b3b083b86370636032b3803260
private theorem box11663_12_gram146_checked : box11663_12_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram146_run (by decide +kernel)

private def box11663_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram145_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_12_gram147_run0 : Option (Grid 12) := box11663_12_gram147_run0Rows.map Grid.ofRows
private theorem box11663_12_gram147_run0_eq : (box11663_12_gram145_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_12_gram147_run0 := by decide +kernel

private theorem box11663_12_gram147_run : box11663_12_gram145_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_12_gram147_run0 :=
  box11663_12_gram147_run0_eq

def box11663_12_gram147 : Tree 12 := .close 1 0xb986
private theorem box11663_12_gram147_checked : box11663_12_gram147.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram147_run (by decide +kernel)

def box11663_12_gram145 : Tree 12 := .split 35 0x96b86098b863b06390636032b360326064b96098906360323260609890b69386b06360323260609890b69083b06360323260609893b690b66032326096b8609890b6b863b380 8 11 (-59836491450441) box11663_12_gram146 box11663_12_gram147
private theorem box11663_12_gram145_checked : box11663_12_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram145_run box11663_12_gram145_left_eq box11663_12_gram145_right_eq box11663_12_gram146_checked box11663_12_gram147_checked

private theorem box11663_12_gram148_run : box11663_12_gram144_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram144_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram144_right

private def box11663_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram144_right 0 0 3 11 (163089952817594) false).map Grid.toRows)
private def box11663_12_gram148_left : Option (Grid 12) := box11663_12_gram148_leftRows.map Grid.ofRows
private theorem box11663_12_gram148_left_eq : splitChild? row11663Orientation.signs box11663_12_gram144_right 0 0 3 11 (163089952817594) false = box11663_12_gram148_left := by decide +kernel

private def box11663_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram144_right 0 0 3 11 (163089952817594) true).map Grid.toRows)
private def box11663_12_gram148_right : Option (Grid 12) := box11663_12_gram148_rightRows.map Grid.ofRows
private theorem box11663_12_gram148_right_eq : splitChild? row11663Orientation.signs box11663_12_gram144_right 0 0 3 11 (163089952817594) true = box11663_12_gram148_right := by decide +kernel

private theorem box11663_12_gram149_run : box11663_12_gram148_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram148_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram148_left

private def box11663_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram148_left 0 0 0 11 (173693487255781) false).map Grid.toRows)
private def box11663_12_gram149_left : Option (Grid 12) := box11663_12_gram149_leftRows.map Grid.ofRows
private theorem box11663_12_gram149_left_eq : splitChild? row11663Orientation.signs box11663_12_gram148_left 0 0 0 11 (173693487255781) false = box11663_12_gram149_left := by decide +kernel

private def box11663_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram148_left 0 0 0 11 (173693487255781) true).map Grid.toRows)
private def box11663_12_gram149_right : Option (Grid 12) := box11663_12_gram149_rightRows.map Grid.ofRows
private theorem box11663_12_gram149_right_eq : splitChild? row11663Orientation.signs box11663_12_gram148_left 0 0 0 11 (173693487255781) true = box11663_12_gram149_right := by decide +kernel

private theorem box11663_12_gram150_run : box11663_12_gram149_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram149_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram149_left

private def box11663_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram149_left 0 0 8 11 (-59430080937956) false).map Grid.toRows)
private def box11663_12_gram150_left : Option (Grid 12) := box11663_12_gram150_leftRows.map Grid.ofRows
private theorem box11663_12_gram150_left_eq : splitChild? row11663Orientation.signs box11663_12_gram149_left 0 0 8 11 (-59430080937956) false = box11663_12_gram150_left := by decide +kernel

private def box11663_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram149_left 0 0 8 11 (-59430080937956) true).map Grid.toRows)
private def box11663_12_gram150_right : Option (Grid 12) := box11663_12_gram150_rightRows.map Grid.ofRows
private theorem box11663_12_gram150_right_eq : splitChild? row11663Orientation.signs box11663_12_gram149_left 0 0 8 11 (-59430080937956) true = box11663_12_gram150_right := by decide +kernel

private theorem box11663_12_gram151_run : box11663_12_gram150_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram150_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram150_left

private def box11663_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram150_left 0 0 3 11 (140241638609884) false).map Grid.toRows)
private def box11663_12_gram151_left : Option (Grid 12) := box11663_12_gram151_leftRows.map Grid.ofRows
private theorem box11663_12_gram151_left_eq : splitChild? row11663Orientation.signs box11663_12_gram150_left 0 0 3 11 (140241638609884) false = box11663_12_gram151_left := by decide +kernel

private def box11663_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram150_left 0 0 3 11 (140241638609884) true).map Grid.toRows)
private def box11663_12_gram151_right : Option (Grid 12) := box11663_12_gram151_rightRows.map Grid.ofRows
private theorem box11663_12_gram151_right_eq : splitChild? row11663Orientation.signs box11663_12_gram150_left 0 0 3 11 (140241638609884) true = box11663_12_gram151_right := by decide +kernel

private def box11663_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram151_left.bind (run row11663Orientation.signs 32 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b2639132439132b02130a3b893b692b69386b37676b3b263913232b0213096b893b692b69386b37676b3b863b26332b064b996b8b37676b3b863b26332b0b37676b3b26332b0))).map Grid.toRows)
private def box11663_12_gram152_run0 : Option (Grid 12) := box11663_12_gram152_run0Rows.map Grid.ofRows
private theorem box11663_12_gram152_run0_eq : (box11663_12_gram151_left.bind (run row11663Orientation.signs 32 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b2639132439132b02130a3b893b692b69386b37676b3b263913232b0213096b893b692b69386b37676b3b863b26332b064b996b8b37676b3b863b26332b0b37676b3b26332b0)) = box11663_12_gram152_run0 := by decide +kernel

private def box11663_12_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram152_run0.bind (run row11663Orientation.signs 32 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b26391324391))).map Grid.toRows)
private def box11663_12_gram152_run32 : Option (Grid 12) := box11663_12_gram152_run32Rows.map Grid.ofRows
private theorem box11663_12_gram152_run32_eq : (box11663_12_gram152_run0.bind (run row11663Orientation.signs 32 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b26391324391)) = box11663_12_gram152_run32 := by decide +kernel

private def box11663_12_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram152_run32.bind (run row11663Orientation.signs 13 0x64323240431042a5a254a4936493a29342634063403164304310))).map Grid.toRows)
private def box11663_12_gram152_run64 : Option (Grid 12) := box11663_12_gram152_run64Rows.map Grid.ofRows
private theorem box11663_12_gram152_run64_eq : (box11663_12_gram152_run32.bind (run row11663Orientation.signs 13 0x64323240431042a5a254a4936493a29342634063403164304310)) = box11663_12_gram152_run64 := by decide +kernel

private theorem box11663_12_gram152_run : box11663_12_gram151_left.bind (run row11663Orientation.signs 77 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b2639132439132b02130a3b893b692b69386b37676b3b263913232b0213096b893b692b69386b37676b3b863b26332b064b996b8b37676b3b863b26332b0b37676b3b26332b0) = box11663_12_gram152_run64 :=
  run_from_eq row11663Orientation.signs 32 45 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b2639132439132b02130a3b893b692b69386b37676b3b263913232b0213096b893b692b69386b37676b3b863b26332b064b996b8b37676b3b863b26332b0b37676b3b26332b0 box11663_12_gram152_run0_eq (run_from_eq row11663Orientation.signs 32 13 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b26391324391 box11663_12_gram152_run32_eq (box11663_12_gram152_run64_eq))

def box11663_12_gram152 : Tree 12 := .close 77 0x64323240431042a5a254a4936493a2934263406340316430431040636032403132b043106493b2634063403132b04310b2634063643243914031913260324391402132b0213092b6b37642a576b36493a2934293b2639132439132b02130a3b893b692b69386b37676b3b263913232b0213096b893b692b69386b37676b3b863b26332b064b996b8b37676b3b863b26332b0b37676b3b26332b0
private theorem box11663_12_gram152_checked : box11663_12_gram152.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram152_run (by decide +kernel)

private def box11663_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram151_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_12_gram153_run0 : Option (Grid 12) := box11663_12_gram153_run0Rows.map Grid.ofRows
private theorem box11663_12_gram153_run0_eq : (box11663_12_gram151_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_12_gram153_run0 := by decide +kernel

private theorem box11663_12_gram153_run : box11663_12_gram151_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_12_gram153_run0 :=
  box11663_12_gram153_run0_eq

def box11663_12_gram153 : Tree 12 := .close 1 0xb083
private theorem box11663_12_gram153_checked : box11663_12_gram153.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram153_run (by decide +kernel)

def box11663_12_gram151 : Tree 12 := .split 0 0x0 3 11 (140241638609884) box11663_12_gram152 box11663_12_gram153
private theorem box11663_12_gram151_checked : box11663_12_gram151.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram150_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram151_run box11663_12_gram151_left_eq box11663_12_gram151_right_eq box11663_12_gram152_checked box11663_12_gram153_checked

private def box11663_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram150_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_12_gram154_run0 : Option (Grid 12) := box11663_12_gram154_run0Rows.map Grid.ofRows
private theorem box11663_12_gram154_run0_eq : (box11663_12_gram150_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_12_gram154_run0 := by decide +kernel

private theorem box11663_12_gram154_run : box11663_12_gram150_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_12_gram154_run0 :=
  box11663_12_gram154_run0_eq

def box11663_12_gram154 : Tree 12 := .close 1 0xb986
private theorem box11663_12_gram154_checked : box11663_12_gram154.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram150_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram154_run (by decide +kernel)

def box11663_12_gram150 : Tree 12 := .split 0 0x0 8 11 (-59430080937956) box11663_12_gram151 box11663_12_gram154
private theorem box11663_12_gram150_checked : box11663_12_gram150.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram149_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram150_run box11663_12_gram150_left_eq box11663_12_gram150_right_eq box11663_12_gram151_checked box11663_12_gram154_checked

private theorem box11663_12_gram155_run : box11663_12_gram149_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram149_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram149_right

private def box11663_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram149_right 0 0 8 11 (-59430080937956) false).map Grid.toRows)
private def box11663_12_gram155_left : Option (Grid 12) := box11663_12_gram155_leftRows.map Grid.ofRows
private theorem box11663_12_gram155_left_eq : splitChild? row11663Orientation.signs box11663_12_gram149_right 0 0 8 11 (-59430080937956) false = box11663_12_gram155_left := by decide +kernel

private def box11663_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram149_right 0 0 8 11 (-59430080937956) true).map Grid.toRows)
private def box11663_12_gram155_right : Option (Grid 12) := box11663_12_gram155_rightRows.map Grid.ofRows
private theorem box11663_12_gram155_right_eq : splitChild? row11663Orientation.signs box11663_12_gram149_right 0 0 8 11 (-59430080937956) true = box11663_12_gram155_right := by decide +kernel

private def box11663_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram155_left.bind (run row11663Orientation.signs 1 0x9386))).map Grid.toRows)
private def box11663_12_gram156_run0 : Option (Grid 12) := box11663_12_gram156_run0Rows.map Grid.ofRows
private theorem box11663_12_gram156_run0_eq : (box11663_12_gram155_left.bind (run row11663Orientation.signs 1 0x9386)) = box11663_12_gram156_run0 := by decide +kernel

private theorem box11663_12_gram156_run : box11663_12_gram155_left.bind (run row11663Orientation.signs 1 0x9386) = box11663_12_gram156_run0 :=
  box11663_12_gram156_run0_eq

private def box11663_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram156_run0 0 0 3 11 (140241638609884) false).map Grid.toRows)
private def box11663_12_gram156_left : Option (Grid 12) := box11663_12_gram156_leftRows.map Grid.ofRows
private theorem box11663_12_gram156_left_eq : splitChild? row11663Orientation.signs box11663_12_gram156_run0 0 0 3 11 (140241638609884) false = box11663_12_gram156_left := by decide +kernel

private def box11663_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram156_run0 0 0 3 11 (140241638609884) true).map Grid.toRows)
private def box11663_12_gram156_right : Option (Grid 12) := box11663_12_gram156_rightRows.map Grid.ofRows
private theorem box11663_12_gram156_right_eq : splitChild? row11663Orientation.signs box11663_12_gram156_run0 0 0 3 11 (140241638609884) true = box11663_12_gram156_right := by decide +kernel

private def box11663_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram156_left.bind (run row11663Orientation.signs 14 0x632032b6b37676b360b3b063603232b0b230b37676b3b26332b0b230))).map Grid.toRows)
private def box11663_12_gram157_run0 : Option (Grid 12) := box11663_12_gram157_run0Rows.map Grid.ofRows
private theorem box11663_12_gram157_run0_eq : (box11663_12_gram156_left.bind (run row11663Orientation.signs 14 0x632032b6b37676b360b3b063603232b0b230b37676b3b26332b0b230)) = box11663_12_gram157_run0 := by decide +kernel

private theorem box11663_12_gram157_run : box11663_12_gram156_left.bind (run row11663Orientation.signs 14 0x632032b6b37676b360b3b063603232b0b230b37676b3b26332b0b230) = box11663_12_gram157_run0 :=
  box11663_12_gram157_run0_eq

def box11663_12_gram157 : Tree 12 := .close 14 0x632032b6b37676b360b3b063603232b0b230b37676b3b26332b0b230
private theorem box11663_12_gram157_checked : box11663_12_gram157.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram157_run (by decide +kernel)

private def box11663_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram156_right.bind (run row11663Orientation.signs 1 0x96b3))).map Grid.toRows)
private def box11663_12_gram158_run0 : Option (Grid 12) := box11663_12_gram158_run0Rows.map Grid.ofRows
private theorem box11663_12_gram158_run0_eq : (box11663_12_gram156_right.bind (run row11663Orientation.signs 1 0x96b3)) = box11663_12_gram158_run0 := by decide +kernel

private theorem box11663_12_gram158_run : box11663_12_gram156_right.bind (run row11663Orientation.signs 1 0x96b3) = box11663_12_gram158_run0 :=
  box11663_12_gram158_run0_eq

def box11663_12_gram158 : Tree 12 := .close 1 0x96b3
private theorem box11663_12_gram158_checked : box11663_12_gram158.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram158_run (by decide +kernel)

def box11663_12_gram156 : Tree 12 := .split 1 0x9386 3 11 (140241638609884) box11663_12_gram157 box11663_12_gram158
private theorem box11663_12_gram156_checked : box11663_12_gram156.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram156_run box11663_12_gram156_left_eq box11663_12_gram156_right_eq box11663_12_gram157_checked box11663_12_gram158_checked

private def box11663_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram155_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_12_gram159_run0 : Option (Grid 12) := box11663_12_gram159_run0Rows.map Grid.ofRows
private theorem box11663_12_gram159_run0_eq : (box11663_12_gram155_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_12_gram159_run0 := by decide +kernel

private theorem box11663_12_gram159_run : box11663_12_gram155_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_12_gram159_run0 :=
  box11663_12_gram159_run0_eq

def box11663_12_gram159 : Tree 12 := .close 1 0xb986
private theorem box11663_12_gram159_checked : box11663_12_gram159.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram159_run (by decide +kernel)

def box11663_12_gram155 : Tree 12 := .split 0 0x0 8 11 (-59430080937956) box11663_12_gram156 box11663_12_gram159
private theorem box11663_12_gram155_checked : box11663_12_gram155.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram155_run box11663_12_gram155_left_eq box11663_12_gram155_right_eq box11663_12_gram156_checked box11663_12_gram159_checked

def box11663_12_gram149 : Tree 12 := .split 0 0x0 0 11 (173693487255781) box11663_12_gram150 box11663_12_gram155
private theorem box11663_12_gram149_checked : box11663_12_gram149.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram148_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram149_run box11663_12_gram149_left_eq box11663_12_gram149_right_eq box11663_12_gram150_checked box11663_12_gram155_checked

private def box11663_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram148_right.bind (run row11663Orientation.signs 1 0xb963))).map Grid.toRows)
private def box11663_12_gram160_run0 : Option (Grid 12) := box11663_12_gram160_run0Rows.map Grid.ofRows
private theorem box11663_12_gram160_run0_eq : (box11663_12_gram148_right.bind (run row11663Orientation.signs 1 0xb963)) = box11663_12_gram160_run0 := by decide +kernel

private theorem box11663_12_gram160_run : box11663_12_gram148_right.bind (run row11663Orientation.signs 1 0xb963) = box11663_12_gram160_run0 :=
  box11663_12_gram160_run0_eq

def box11663_12_gram160 : Tree 12 := .close 1 0xb963
private theorem box11663_12_gram160_checked : box11663_12_gram160.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram160_run (by decide +kernel)

def box11663_12_gram148 : Tree 12 := .split 0 0x0 3 11 (163089952817594) box11663_12_gram149 box11663_12_gram160
private theorem box11663_12_gram148_checked : box11663_12_gram148.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram144_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram148_run box11663_12_gram148_left_eq box11663_12_gram148_right_eq box11663_12_gram149_checked box11663_12_gram160_checked

def box11663_12_gram144 : Tree 12 := .split 7 0x908396b893b66083b863a3b763b7 0 11 (138796424582922) box11663_12_gram145 box11663_12_gram148
theorem box11663_12_gram144_checked : box11663_12_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram144_run box11663_12_gram144_left_eq box11663_12_gram144_right_eq box11663_12_gram145_checked box11663_12_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
