module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14.Bounds

/-! # Gram checks for row 11987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0756052548084708750))).map Grid.toRows)
private def box11987_14_gram39_run0 : Option (Grid 12) := box11987_14_gram39_run0Rows.map Grid.ofRows
private theorem box11987_14_gram39_run0_eq : (box11987_14_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0756052548084708750)) = box11987_14_gram39_run0 := by decide +kernel

private theorem box11987_14_gram39_run : box11987_14_gram1_right.bind (run row11987Orientation.signs 10 0x53a8b085a085b875a875b0756052548084708750) = box11987_14_gram39_run0 :=
  box11987_14_gram39_run0_eq

private def box11987_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram39_run0 0 0 0 7 (68815655833623) false).map Grid.toRows)
private def box11987_14_gram39_left : Option (Grid 12) := box11987_14_gram39_leftRows.map Grid.ofRows
private theorem box11987_14_gram39_left_eq : splitChild? row11987Orientation.signs box11987_14_gram39_run0 0 0 0 7 (68815655833623) false = box11987_14_gram39_left := by decide +kernel

private def box11987_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram39_run0 0 0 0 7 (68815655833623) true).map Grid.toRows)
private def box11987_14_gram39_right : Option (Grid 12) := box11987_14_gram39_rightRows.map Grid.ofRows
private theorem box11987_14_gram39_right_eq : splitChild? row11987Orientation.signs box11987_14_gram39_run0 0 0 0 7 (68815655833623) true = box11987_14_gram39_right := by decide +kernel

private def box11987_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram39_left.bind (run row11987Orientation.signs 2 0x42102170))).map Grid.toRows)
private def box11987_14_gram40_run0 : Option (Grid 12) := box11987_14_gram40_run0Rows.map Grid.ofRows
private theorem box11987_14_gram40_run0_eq : (box11987_14_gram39_left.bind (run row11987Orientation.signs 2 0x42102170)) = box11987_14_gram40_run0 := by decide +kernel

private theorem box11987_14_gram40_run : box11987_14_gram39_left.bind (run row11987Orientation.signs 2 0x42102170) = box11987_14_gram40_run0 :=
  box11987_14_gram40_run0_eq

private def box11987_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram40_run0 0 0 0 5 (141449171799439) false).map Grid.toRows)
private def box11987_14_gram40_left : Option (Grid 12) := box11987_14_gram40_leftRows.map Grid.ofRows
private theorem box11987_14_gram40_left_eq : splitChild? row11987Orientation.signs box11987_14_gram40_run0 0 0 0 5 (141449171799439) false = box11987_14_gram40_left := by decide +kernel

private def box11987_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram40_run0 0 0 0 5 (141449171799439) true).map Grid.toRows)
private def box11987_14_gram40_right : Option (Grid 12) := box11987_14_gram40_rightRows.map Grid.ofRows
private theorem box11987_14_gram40_right_eq : splitChild? row11987Orientation.signs box11987_14_gram40_run0 0 0 0 5 (141449171799439) true = box11987_14_gram40_right := by decide +kernel

private theorem box11987_14_gram41_run : box11987_14_gram40_left.bind (run row11987Orientation.signs 0 0x0) = box11987_14_gram40_left :=
  run_from_zero row11987Orientation.signs 0 box11987_14_gram40_left

private def box11987_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram40_left 0 0 0 7 (50766587332148) false).map Grid.toRows)
private def box11987_14_gram41_left : Option (Grid 12) := box11987_14_gram41_leftRows.map Grid.ofRows
private theorem box11987_14_gram41_left_eq : splitChild? row11987Orientation.signs box11987_14_gram40_left 0 0 0 7 (50766587332148) false = box11987_14_gram41_left := by decide +kernel

private def box11987_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram40_left 0 0 0 7 (50766587332148) true).map Grid.toRows)
private def box11987_14_gram41_right : Option (Grid 12) := box11987_14_gram41_rightRows.map Grid.ofRows
private theorem box11987_14_gram41_right_eq : splitChild? row11987Orientation.signs box11987_14_gram40_left 0 0 0 7 (50766587332148) true = box11987_14_gram41_right := by decide +kernel

private def box11987_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram41_left.bind (run row11987Orientation.signs 9 0x54ba53a8a875b470b0758073407187307130))).map Grid.toRows)
private def box11987_14_gram42_run0 : Option (Grid 12) := box11987_14_gram42_run0Rows.map Grid.ofRows
private theorem box11987_14_gram42_run0_eq : (box11987_14_gram41_left.bind (run row11987Orientation.signs 9 0x54ba53a8a875b470b0758073407187307130)) = box11987_14_gram42_run0 := by decide +kernel

private theorem box11987_14_gram42_run : box11987_14_gram41_left.bind (run row11987Orientation.signs 9 0x54ba53a8a875b470b0758073407187307130) = box11987_14_gram42_run0 :=
  box11987_14_gram42_run0_eq

private def box11987_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram42_run0 0 0 0 5 (127670003865997) false).map Grid.toRows)
private def box11987_14_gram42_left : Option (Grid 12) := box11987_14_gram42_leftRows.map Grid.ofRows
private theorem box11987_14_gram42_left_eq : splitChild? row11987Orientation.signs box11987_14_gram42_run0 0 0 0 5 (127670003865997) false = box11987_14_gram42_left := by decide +kernel

private def box11987_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram42_run0 0 0 0 5 (127670003865997) true).map Grid.toRows)
private def box11987_14_gram42_right : Option (Grid 12) := box11987_14_gram42_rightRows.map Grid.ofRows
private theorem box11987_14_gram42_right_eq : splitChild? row11987Orientation.signs box11987_14_gram42_run0 0 0 0 5 (127670003865997) true = box11987_14_gram42_right := by decide +kernel

private def box11987_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram42_left.bind (run row11987Orientation.signs 17 0x70545473745140517041534051407130431043754075517470545470537074505120))).map Grid.toRows)
private def box11987_14_gram43_run0 : Option (Grid 12) := box11987_14_gram43_run0Rows.map Grid.ofRows
private theorem box11987_14_gram43_run0_eq : (box11987_14_gram42_left.bind (run row11987Orientation.signs 17 0x70545473745140517041534051407130431043754075517470545470537074505120)) = box11987_14_gram43_run0 := by decide +kernel

private theorem box11987_14_gram43_run : box11987_14_gram42_left.bind (run row11987Orientation.signs 17 0x70545473745140517041534051407130431043754075517470545470537074505120) = box11987_14_gram43_run0 :=
  box11987_14_gram43_run0_eq

def box11987_14_gram43 : Tree 12 := .close 17 0x70545473745140517041534051407130431043754075517470545470537074505120
private theorem box11987_14_gram43_checked : box11987_14_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram43_run (by decide +kernel)

private def box11987_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram42_right.bind (run row11987Orientation.signs 32 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b2857285b085b875b1a451748254b054a1837183807360725480847042708170b450825087308130513053a8a3b780b5b385b085a875b375b0548073605253708750))).map Grid.toRows)
private def box11987_14_gram44_run0 : Option (Grid 12) := box11987_14_gram44_run0Rows.map Grid.ofRows
private theorem box11987_14_gram44_run0_eq : (box11987_14_gram42_right.bind (run row11987Orientation.signs 32 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b2857285b085b875b1a451748254b054a1837183807360725480847042708170b450825087308130513053a8a3b780b5b385b085a875b375b0548073605253708750)) = box11987_14_gram44_run0 := by decide +kernel

private def box11987_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram44_run0.bind (run row11987Orientation.signs 32 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b285))).map Grid.toRows)
private def box11987_14_gram44_run32 : Option (Grid 12) := box11987_14_gram44_run32Rows.map Grid.ofRows
private theorem box11987_14_gram44_run32_eq : (box11987_14_gram44_run0.bind (run row11987Orientation.signs 32 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b285)) = box11987_14_gram44_run32 := by decide +kernel

private def box11987_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram44_run32.bind (run row11987Orientation.signs 25 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b8))).map Grid.toRows)
private def box11987_14_gram44_run64 : Option (Grid 12) := box11987_14_gram44_run64Rows.map Grid.ofRows
private theorem box11987_14_gram44_run64_eq : (box11987_14_gram44_run32.bind (run row11987Orientation.signs 25 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b8)) = box11987_14_gram44_run64 := by decide +kernel

private theorem box11987_14_gram44_run : box11987_14_gram42_right.bind (run row11987Orientation.signs 89 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b2857285b085b875b1a451748254b054a1837183807360725480847042708170b450825087308130513053a8a3b780b5b385b085a875b375b0548073605253708750) = box11987_14_gram44_run64 :=
  run_from_eq row11987Orientation.signs 32 57 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b2857285b085b875b1a451748254b054a1837183807360725480847042708170b450825087308130513053a8a3b780b5b385b085a875b375b0548073605253708750 box11987_14_gram44_run0_eq (run_from_eq row11987Orientation.signs 32 25 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b285 box11987_14_gram44_run32_eq (box11987_14_gram44_run64_eq))

def box11987_14_gram44 : Tree 12 := .close 89 0x6540652054ba60b8649880b540b5b085b8758694b054807360b24071b25186b0b48084706470b17021708450873054ba51b881b580b540b5b2857285b085b87551748254b154b05471835183807360b260724071b25176b04270b17081702170b4508250873074ba54ba51b881b580b5b2857285b085b875b1a451748254b054a1837183807360725480847042708170b450825087308130513053a8a3b780b5b385b085a875b375b0548073605253708750
private theorem box11987_14_gram44_checked : box11987_14_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram44_run (by decide +kernel)

def box11987_14_gram42 : Tree 12 := .split 9 0x54ba53a8a875b470b0758073407187307130 0 5 (127670003865997) box11987_14_gram43 box11987_14_gram44
private theorem box11987_14_gram42_checked : box11987_14_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram42_run box11987_14_gram42_left_eq box11987_14_gram42_right_eq box11987_14_gram43_checked box11987_14_gram44_checked

private def box11987_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram41_right.bind (run row11987Orientation.signs 18 0x80b590a4b054a98354baa3b7b375b470534054ba53a8a875a0744071b470517087507130))).map Grid.toRows)
private def box11987_14_gram45_run0 : Option (Grid 12) := box11987_14_gram45_run0Rows.map Grid.ofRows
private theorem box11987_14_gram45_run0_eq : (box11987_14_gram41_right.bind (run row11987Orientation.signs 18 0x80b590a4b054a98354baa3b7b375b470534054ba53a8a875a0744071b470517087507130)) = box11987_14_gram45_run0 := by decide +kernel

private theorem box11987_14_gram45_run : box11987_14_gram41_right.bind (run row11987Orientation.signs 18 0x80b590a4b054a98354baa3b7b375b470534054ba53a8a875a0744071b470517087507130) = box11987_14_gram45_run0 :=
  box11987_14_gram45_run0_eq

private def box11987_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram45_run0 0 0 0 5 (127670003865997) false).map Grid.toRows)
private def box11987_14_gram45_left : Option (Grid 12) := box11987_14_gram45_leftRows.map Grid.ofRows
private theorem box11987_14_gram45_left_eq : splitChild? row11987Orientation.signs box11987_14_gram45_run0 0 0 0 5 (127670003865997) false = box11987_14_gram45_left := by decide +kernel

private def box11987_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram45_run0 0 0 0 5 (127670003865997) true).map Grid.toRows)
private def box11987_14_gram45_right : Option (Grid 12) := box11987_14_gram45_rightRows.map Grid.ofRows
private theorem box11987_14_gram45_right_eq : splitChild? row11987Orientation.signs box11987_14_gram45_run0 0 0 0 5 (127670003865997) true = box11987_14_gram45_right := by decide +kernel

private def box11987_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram45_left.bind (run row11987Orientation.signs 32 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a18376b26072b25181b582a5b1a45174b054a183b17081702170b850b4508450a2508250534074ba54ba51b8a0b7b27681b580b5b1a45174b054a1838170b850b450))).map Grid.toRows)
private def box11987_14_gram46_run0 : Option (Grid 12) := box11987_14_gram46_run0Rows.map Grid.ofRows
private theorem box11987_14_gram46_run0_eq : (box11987_14_gram45_left.bind (run row11987Orientation.signs 32 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a18376b26072b25181b582a5b1a45174b054a183b17081702170b850b4508450a2508250534074ba54ba51b8a0b7b27681b580b5b1a45174b054a1838170b850b450)) = box11987_14_gram46_run0 := by decide +kernel

private def box11987_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram46_run0.bind (run row11987Orientation.signs 20 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a183))).map Grid.toRows)
private def box11987_14_gram46_run32 : Option (Grid 12) := box11987_14_gram46_run32Rows.map Grid.ofRows
private theorem box11987_14_gram46_run32_eq : (box11987_14_gram46_run0.bind (run row11987Orientation.signs 20 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a183)) = box11987_14_gram46_run32 := by decide +kernel

private theorem box11987_14_gram46_run : box11987_14_gram45_left.bind (run row11987Orientation.signs 52 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a18376b26072b25181b582a5b1a45174b054a183b17081702170b850b4508450a2508250534074ba54ba51b8a0b7b27681b580b5b1a45174b054a1838170b850b450) = box11987_14_gram46_run32 :=
  run_from_eq row11987Orientation.signs 32 20 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a18376b26072b25181b582a5b1a45174b054a183b17081702170b850b4508450a2508250534074ba54ba51b8a0b7b27681b580b5b1a45174b054a1838170b850b450 box11987_14_gram46_run0_eq (box11987_14_gram46_run32_eq)

private def box11987_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram46_run32 0 0 0 7 (59791121582885) false).map Grid.toRows)
private def box11987_14_gram46_left : Option (Grid 12) := box11987_14_gram46_leftRows.map Grid.ofRows
private theorem box11987_14_gram46_left_eq : splitChild? row11987Orientation.signs box11987_14_gram46_run32 0 0 0 7 (59791121582885) false = box11987_14_gram46_left := by decide +kernel

private def box11987_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram46_run32 0 0 0 7 (59791121582885) true).map Grid.toRows)
private def box11987_14_gram46_right : Option (Grid 12) := box11987_14_gram46_rightRows.map Grid.ofRows
private theorem box11987_14_gram46_right_eq : splitChild? row11987Orientation.signs box11987_14_gram46_run32 0 0 0 7 (59791121582885) true = box11987_14_gram46_right := by decide +kernel

private def box11987_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram46_left.bind (run row11987Orientation.signs 32 0x706464b260b24071b451b251425176b064705470b170517021707450725042b6b276b475b0754075517460745074b1547154b05476b260b24071b451b25164705470b17051702170745072507130))).map Grid.toRows)
private def box11987_14_gram47_run0 : Option (Grid 12) := box11987_14_gram47_run0Rows.map Grid.ofRows
private theorem box11987_14_gram47_run0_eq : (box11987_14_gram46_left.bind (run row11987Orientation.signs 32 0x706464b260b24071b451b251425176b064705470b170517021707450725042b6b276b475b0754075517460745074b1547154b05476b260b24071b451b25164705470b17051702170745072507130)) = box11987_14_gram47_run0 := by decide +kernel

private def box11987_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram47_run0.bind (run row11987Orientation.signs 7 0x706464b260b24071b451b2514251))).map Grid.toRows)
private def box11987_14_gram47_run32 : Option (Grid 12) := box11987_14_gram47_run32Rows.map Grid.ofRows
private theorem box11987_14_gram47_run32_eq : (box11987_14_gram47_run0.bind (run row11987Orientation.signs 7 0x706464b260b24071b451b2514251)) = box11987_14_gram47_run32 := by decide +kernel

private theorem box11987_14_gram47_run : box11987_14_gram46_left.bind (run row11987Orientation.signs 39 0x706464b260b24071b451b251425176b064705470b170517021707450725042b6b276b475b0754075517460745074b1547154b05476b260b24071b451b25164705470b17051702170745072507130) = box11987_14_gram47_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0x706464b260b24071b451b251425176b064705470b170517021707450725042b6b276b475b0754075517460745074b1547154b05476b260b24071b451b25164705470b17051702170745072507130 box11987_14_gram47_run0_eq (box11987_14_gram47_run32_eq)

def box11987_14_gram47 : Tree 12 := .close 39 0x706464b260b24071b451b251425176b064705470b170517021707450725042b6b276b475b0754075517460745074b1547154b05476b260b24071b451b25164705470b17051702170745072507130
private theorem box11987_14_gram47_checked : box11987_14_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram47_run (by decide +kernel)

private def box11987_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram46_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b1702170b850845051b895a881b580b57285b875908451748254b0544271407184702170875072507130))).map Grid.toRows)
private def box11987_14_gram48_run0 : Option (Grid 12) := box11987_14_gram48_run0Rows.map Grid.ofRows
private theorem box11987_14_gram48_run0_eq : (box11987_14_gram46_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b1702170b850845051b895a881b580b57285b875908451748254b0544271407184702170875072507130)) = box11987_14_gram48_run0 := by decide +kernel

private theorem box11987_14_gram48_run : box11987_14_gram46_right.bind (run row11987Orientation.signs 30 0x429892b6b985928582544271b25195808470b1702170b850845051b895a881b580b57285b875908451748254b0544271407184702170875072507130) = box11987_14_gram48_run0 :=
  box11987_14_gram48_run0_eq

def box11987_14_gram48 : Tree 12 := .close 30 0x429892b6b985928582544271b25195808470b1702170b850845051b895a881b580b57285b875908451748254b0544271407184702170875072507130
private theorem box11987_14_gram48_checked : box11987_14_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram48_run (by decide +kernel)

def box11987_14_gram46 : Tree 12 := .split 52 0x76b2b25151b8b27681b5b1a490a4a18376b2b251a98051b8a3b7b27681b57285b375b1a490a4a18376b26072b25181b582a5b1a45174b054a183b17081702170b850b4508450a2508250534074ba54ba51b8a0b7b27681b580b5b1a45174b054a1838170b850b450 0 7 (59791121582885) box11987_14_gram47 box11987_14_gram48
private theorem box11987_14_gram46_checked : box11987_14_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram46_run box11987_14_gram46_left_eq box11987_14_gram46_right_eq box11987_14_gram47_checked box11987_14_gram48_checked

private def box11987_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram45_right.bind (run row11987Orientation.signs 31 0xb096b985908460b26072407174a0958084708450b250713095a890a8a0b780b570a5b2857285b085a085b875a875b0759084825484708750845082504250))).map Grid.toRows)
private def box11987_14_gram49_run0 : Option (Grid 12) := box11987_14_gram49_run0Rows.map Grid.ofRows
private theorem box11987_14_gram49_run0_eq : (box11987_14_gram45_right.bind (run row11987Orientation.signs 31 0xb096b985908460b26072407174a0958084708450b250713095a890a8a0b780b570a5b2857285b085a085b875a875b0759084825484708750845082504250)) = box11987_14_gram49_run0 := by decide +kernel

private theorem box11987_14_gram49_run : box11987_14_gram45_right.bind (run row11987Orientation.signs 31 0xb096b985908460b26072407174a0958084708450b250713095a890a8a0b780b570a5b2857285b085a085b875a875b0759084825484708750845082504250) = box11987_14_gram49_run0 :=
  box11987_14_gram49_run0_eq

def box11987_14_gram49 : Tree 12 := .close 31 0xb096b985908460b26072407174a0958084708450b250713095a890a8a0b780b570a5b2857285b085a085b875a875b0759084825484708750845082504250
private theorem box11987_14_gram49_checked : box11987_14_gram49.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram49_run (by decide +kernel)

def box11987_14_gram45 : Tree 12 := .split 18 0x80b590a4b054a98354baa3b7b375b470534054ba53a8a875a0744071b470517087507130 0 5 (127670003865997) box11987_14_gram46 box11987_14_gram49
private theorem box11987_14_gram45_checked : box11987_14_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram45_run box11987_14_gram45_left_eq box11987_14_gram45_right_eq box11987_14_gram46_checked box11987_14_gram49_checked

def box11987_14_gram41 : Tree 12 := .split 0 0x0 0 7 (50766587332148) box11987_14_gram42 box11987_14_gram45
private theorem box11987_14_gram41_checked : box11987_14_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram41_run box11987_14_gram41_left_eq box11987_14_gram41_right_eq box11987_14_gram42_checked box11987_14_gram45_checked

private def box11987_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram40_right.bind (run row11987Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11987_14_gram50_run0 : Option (Grid 12) := box11987_14_gram50_run0Rows.map Grid.ofRows
private theorem box11987_14_gram50_run0_eq : (box11987_14_gram40_right.bind (run row11987Orientation.signs 1 0x5130)) = box11987_14_gram50_run0 := by decide +kernel

private theorem box11987_14_gram50_run : box11987_14_gram40_right.bind (run row11987Orientation.signs 1 0x5130) = box11987_14_gram50_run0 :=
  box11987_14_gram50_run0_eq

def box11987_14_gram50 : Tree 12 := .close 1 0x5130
private theorem box11987_14_gram50_checked : box11987_14_gram50.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram50_run (by decide +kernel)

def box11987_14_gram40 : Tree 12 := .split 2 0x42102170 0 5 (141449171799439) box11987_14_gram41 box11987_14_gram50
private theorem box11987_14_gram40_checked : box11987_14_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box11987_14_gram40_run box11987_14_gram40_left_eq box11987_14_gram40_right_eq box11987_14_gram41_checked box11987_14_gram50_checked

private def box11987_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram39_right.bind (run row11987Orientation.signs 32 0x84baa0b7b276407176b0b480713084ba74ba80b582a570a54071b4808470713084ba50b870a5b07590a44071a980713050b8a0b780b570a5b07590a4a98342a0a25050b895a853a8a0b7b875a875b075607250728750))).map Grid.toRows)
private def box11987_14_gram51_run0 : Option (Grid 12) := box11987_14_gram51_run0Rows.map Grid.ofRows
private theorem box11987_14_gram51_run0_eq : (box11987_14_gram39_right.bind (run row11987Orientation.signs 32 0x84baa0b7b276407176b0b480713084ba74ba80b582a570a54071b4808470713084ba50b870a5b07590a44071a980713050b8a0b780b570a5b07590a4a98342a0a25050b895a853a8a0b7b875a875b075607250728750)) = box11987_14_gram51_run0 := by decide +kernel

private def box11987_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram51_run0.bind (run row11987Orientation.signs 11 0x84baa0b7b276407176b0b480713084ba74ba80b582a5))).map Grid.toRows)
private def box11987_14_gram51_run32 : Option (Grid 12) := box11987_14_gram51_run32Rows.map Grid.ofRows
private theorem box11987_14_gram51_run32_eq : (box11987_14_gram51_run0.bind (run row11987Orientation.signs 11 0x84baa0b7b276407176b0b480713084ba74ba80b582a5)) = box11987_14_gram51_run32 := by decide +kernel

private theorem box11987_14_gram51_run : box11987_14_gram39_right.bind (run row11987Orientation.signs 43 0x84baa0b7b276407176b0b480713084ba74ba80b582a570a54071b4808470713084ba50b870a5b07590a44071a980713050b8a0b780b570a5b07590a4a98342a0a25050b895a853a8a0b7b875a875b075607250728750) = box11987_14_gram51_run32 :=
  run_from_eq row11987Orientation.signs 32 11 0x84baa0b7b276407176b0b480713084ba74ba80b582a570a54071b4808470713084ba50b870a5b07590a44071a980713050b8a0b780b570a5b07590a4a98342a0a25050b895a853a8a0b7b875a875b075607250728750 box11987_14_gram51_run0_eq (box11987_14_gram51_run32_eq)

private def box11987_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram51_run32 0 0 0 5 (127617960362951) false).map Grid.toRows)
private def box11987_14_gram51_left : Option (Grid 12) := box11987_14_gram51_leftRows.map Grid.ofRows
private theorem box11987_14_gram51_left_eq : splitChild? row11987Orientation.signs box11987_14_gram51_run32 0 0 0 5 (127617960362951) false = box11987_14_gram51_left := by decide +kernel

private def box11987_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_14_gram51_run32 0 0 0 5 (127617960362951) true).map Grid.toRows)
private def box11987_14_gram51_right : Option (Grid 12) := box11987_14_gram51_rightRows.map Grid.ofRows
private theorem box11987_14_gram51_right_eq : splitChild? row11987Orientation.signs box11987_14_gram51_run32 0 0 0 5 (127617960362951) true = box11987_14_gram51_right := by decide +kernel

private def box11987_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram51_left.bind (run row11987Orientation.signs 32 0x908484929072974292a0849097804250a940974054ba429892b690b682a5b98592857285908460b260724071a9809580b4808450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250))).map Grid.toRows)
private def box11987_14_gram52_run0 : Option (Grid 12) := box11987_14_gram52_run0Rows.map Grid.ofRows
private theorem box11987_14_gram52_run0_eq : (box11987_14_gram51_left.bind (run row11987Orientation.signs 32 0x908484929072974292a0849097804250a940974054ba429892b690b682a5b98592857285908460b260724071a9809580b4808450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250)) = box11987_14_gram52_run0 := by decide +kernel

private def box11987_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram52_run0.bind (run row11987Orientation.signs 14 0x908484929072974292a0849097804250a940974054ba429892b690b6))).map Grid.toRows)
private def box11987_14_gram52_run32 : Option (Grid 12) := box11987_14_gram52_run32Rows.map Grid.ofRows
private theorem box11987_14_gram52_run32_eq : (box11987_14_gram52_run0.bind (run row11987Orientation.signs 14 0x908484929072974292a0849097804250a940974054ba429892b690b6)) = box11987_14_gram52_run32 := by decide +kernel

private theorem box11987_14_gram52_run : box11987_14_gram51_left.bind (run row11987Orientation.signs 46 0x908484929072974292a0849097804250a940974054ba429892b690b682a5b98592857285908460b260724071a9809580b4808450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250) = box11987_14_gram52_run32 :=
  run_from_eq row11987Orientation.signs 32 14 0x908484929072974292a0849097804250a940974054ba429892b690b682a5b98592857285908460b260724071a9809580b4808450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250 box11987_14_gram52_run0_eq (box11987_14_gram52_run32_eq)

def box11987_14_gram52 : Tree 12 := .close 46 0x908484929072974292a0849097804250a940974054ba429892b690b682a5b98592857285908460b260724071a9809580b4808450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250
private theorem box11987_14_gram52_checked : box11987_14_gram52.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box11987_14_gram52_run (by decide +kernel)

private def box11987_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_14_gram51_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_14_gram53_run0 : Option (Grid 12) := box11987_14_gram53_run0Rows.map Grid.ofRows
private theorem box11987_14_gram53_run0_eq : (box11987_14_gram51_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_14_gram53_run0 := by decide +kernel

private theorem box11987_14_gram53_run : box11987_14_gram51_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_14_gram53_run0 :=
  box11987_14_gram53_run0_eq

def box11987_14_gram53 : Tree 12 := .close 1 0x7350
private theorem box11987_14_gram53_checked : box11987_14_gram53.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box11987_14_gram53_run (by decide +kernel)

def box11987_14_gram51 : Tree 12 := .split 43 0x84baa0b7b276407176b0b480713084ba74ba80b582a570a54071b4808470713084ba50b870a5b07590a44071a980713050b8a0b780b570a5b07590a4a98342a0a25050b895a853a8a0b7b875a875b075607250728750 0 5 (127617960362951) box11987_14_gram52 box11987_14_gram53
private theorem box11987_14_gram51_checked : box11987_14_gram51.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram51_run box11987_14_gram51_left_eq box11987_14_gram51_right_eq box11987_14_gram52_checked box11987_14_gram53_checked

def box11987_14_gram39 : Tree 12 := .split 10 0x53a8b085a085b875a875b0756052548084708750 0 7 (68815655833623) box11987_14_gram40 box11987_14_gram51
theorem box11987_14_gram39_checked : box11987_14_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_14_gram39_run box11987_14_gram39_left_eq box11987_14_gram39_right_eq box11987_14_gram40_checked box11987_14_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
