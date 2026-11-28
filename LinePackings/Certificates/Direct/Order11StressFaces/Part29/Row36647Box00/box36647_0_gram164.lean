module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram164_run : box36647_0_gram102_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram102_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram102_right

private def box36647_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram102_right 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram164_left : Option (Grid 11) := box36647_0_gram164_leftRows.map Grid.ofRows
private theorem box36647_0_gram164_left_eq : splitChild? row36647Orientation.signs box36647_0_gram102_right 0 0 4 6 (-142622073275568) false = box36647_0_gram164_left := by decide +kernel

private def box36647_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram102_right 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram164_right : Option (Grid 11) := box36647_0_gram164_rightRows.map Grid.ofRows
private theorem box36647_0_gram164_right_eq : splitChild? row36647Orientation.signs box36647_0_gram102_right 0 0 4 6 (-142622073275568) true = box36647_0_gram164_right := by decide +kernel

private def box36647_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram164_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram165_run0 : Option (Grid 11) := box36647_0_gram165_run0Rows.map Grid.ofRows
private theorem box36647_0_gram165_run0_eq : (box36647_0_gram164_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram165_run0 := by decide +kernel

private theorem box36647_0_gram165_run : box36647_0_gram164_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram165_run0 :=
  box36647_0_gram165_run0_eq

private def box36647_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram165_run0 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram165_left : Option (Grid 11) := box36647_0_gram165_leftRows.map Grid.ofRows
private theorem box36647_0_gram165_left_eq : splitChild? row36647Orientation.signs box36647_0_gram165_run0 0 0 4 5 (64583784694397) false = box36647_0_gram165_left := by decide +kernel

private def box36647_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram165_run0 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram165_right : Option (Grid 11) := box36647_0_gram165_rightRows.map Grid.ofRows
private theorem box36647_0_gram165_right_eq : splitChild? row36647Orientation.signs box36647_0_gram165_run0 0 0 4 5 (64583784694397) true = box36647_0_gram165_right := by decide +kernel

private def box36647_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram165_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_0_gram166_run0 : Option (Grid 11) := box36647_0_gram166_run0Rows.map Grid.ofRows
private theorem box36647_0_gram166_run0_eq : (box36647_0_gram165_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_0_gram166_run0 := by decide +kernel

private theorem box36647_0_gram166_run : box36647_0_gram165_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_0_gram166_run0 :=
  box36647_0_gram166_run0_eq

private def box36647_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram166_run0 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram166_left : Option (Grid 11) := box36647_0_gram166_leftRows.map Grid.ofRows
private theorem box36647_0_gram166_left_eq : splitChild? row36647Orientation.signs box36647_0_gram166_run0 0 0 5 6 (168634836135957) false = box36647_0_gram166_left := by decide +kernel

private def box36647_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram166_run0 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram166_right : Option (Grid 11) := box36647_0_gram166_rightRows.map Grid.ofRows
private theorem box36647_0_gram166_right_eq : splitChild? row36647Orientation.signs box36647_0_gram166_run0 0 0 5 6 (168634836135957) true = box36647_0_gram166_right := by decide +kernel

private def box36647_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram166_left.bind (run row36647Orientation.signs 5 0xa0626152425121a5a265))).map Grid.toRows)
private def box36647_0_gram167_run0 : Option (Grid 11) := box36647_0_gram167_run0Rows.map Grid.ofRows
private theorem box36647_0_gram167_run0_eq : (box36647_0_gram166_left.bind (run row36647Orientation.signs 5 0xa0626152425121a5a265)) = box36647_0_gram167_run0 := by decide +kernel

private theorem box36647_0_gram167_run : box36647_0_gram166_left.bind (run row36647Orientation.signs 5 0xa0626152425121a5a265) = box36647_0_gram167_run0 :=
  box36647_0_gram167_run0_eq

private def box36647_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram167_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram167_left : Option (Grid 11) := box36647_0_gram167_leftRows.map Grid.ofRows
private theorem box36647_0_gram167_left_eq : splitChild? row36647Orientation.signs box36647_0_gram167_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram167_left := by decide +kernel

private def box36647_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram167_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram167_right : Option (Grid 11) := box36647_0_gram167_rightRows.map Grid.ofRows
private theorem box36647_0_gram167_right_eq : splitChild? row36647Orientation.signs box36647_0_gram167_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram167_right := by decide +kernel

private def box36647_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram167_left.bind (run row36647Orientation.signs 8 0x42969154956292a1a9649864915485a6a49686949564))).map Grid.toRows)
private def box36647_0_gram168_run0 : Option (Grid 11) := box36647_0_gram168_run0Rows.map Grid.ofRows
private theorem box36647_0_gram168_run0_eq : (box36647_0_gram167_left.bind (run row36647Orientation.signs 8 0x42969154956292a1a9649864915485a6a49686949564)) = box36647_0_gram168_run0 := by decide +kernel

private def box36647_0_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram168_run0.bind (run row36647Orientation.signs 3 0x429691549562))).map Grid.toRows)
private def box36647_0_gram168_run8 : Option (Grid 11) := box36647_0_gram168_run8Rows.map Grid.ofRows
private theorem box36647_0_gram168_run8_eq : (box36647_0_gram168_run0.bind (run row36647Orientation.signs 3 0x429691549562)) = box36647_0_gram168_run8 := by decide +kernel

private theorem box36647_0_gram168_run : box36647_0_gram167_left.bind (run row36647Orientation.signs 11 0x42969154956292a1a9649864915485a6a49686949564) = box36647_0_gram168_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42969154956292a1a9649864915485a6a49686949564 box36647_0_gram168_run0_eq (box36647_0_gram168_run8_eq)

private def box36647_0_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram168_run8 0 0 4 5 (51577403264202) false).map Grid.toRows)
private def box36647_0_gram168_left : Option (Grid 11) := box36647_0_gram168_leftRows.map Grid.ofRows
private theorem box36647_0_gram168_left_eq : splitChild? row36647Orientation.signs box36647_0_gram168_run8 0 0 4 5 (51577403264202) false = box36647_0_gram168_left := by decide +kernel

private def box36647_0_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram168_run8 0 0 4 5 (51577403264202) true).map Grid.toRows)
private def box36647_0_gram168_right : Option (Grid 11) := box36647_0_gram168_rightRows.map Grid.ofRows
private theorem box36647_0_gram168_right_eq : splitChild? row36647Orientation.signs box36647_0_gram168_run8 0 0 4 5 (51577403264202) true = box36647_0_gram168_right := by decide +kernel

private def box36647_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram168_left.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1a9614296619492549154956292a14251))).map Grid.toRows)
private def box36647_0_gram169_run0 : Option (Grid 11) := box36647_0_gram169_run0Rows.map Grid.ofRows
private theorem box36647_0_gram169_run0_eq : (box36647_0_gram168_left.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1a9614296619492549154956292a14251)) = box36647_0_gram169_run0 := by decide +kernel

private def box36647_0_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run0.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1))).map Grid.toRows)
private def box36647_0_gram169_run8 : Option (Grid 11) := box36647_0_gram169_run8Rows.map Grid.ofRows
private theorem box36647_0_gram169_run8_eq : (box36647_0_gram169_run0.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1)) = box36647_0_gram169_run8 := by decide +kernel

private def box36647_0_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run8.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a9))).map Grid.toRows)
private def box36647_0_gram169_run16 : Option (Grid 11) := box36647_0_gram169_run16Rows.map Grid.ofRows
private theorem box36647_0_gram169_run16_eq : (box36647_0_gram169_run8.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a9)) = box36647_0_gram169_run16 := by decide +kernel

private def box36647_0_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run16.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a56194925491542154))).map Grid.toRows)
private def box36647_0_gram169_run24 : Option (Grid 11) := box36647_0_gram169_run24Rows.map Grid.ofRows
private theorem box36647_0_gram169_run24_eq : (box36647_0_gram169_run16.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a56194925491542154)) = box36647_0_gram169_run24 := by decide +kernel

private def box36647_0_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run24.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a96185413120))).map Grid.toRows)
private def box36647_0_gram169_run32 : Option (Grid 11) := box36647_0_gram169_run32Rows.map Grid.ofRows
private theorem box36647_0_gram169_run32_eq : (box36647_0_gram169_run24.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a96185413120)) = box36647_0_gram169_run32 := by decide +kernel

private def box36647_0_gram169_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run32.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154))).map Grid.toRows)
private def box36647_0_gram169_run40 : Option (Grid 11) := box36647_0_gram169_run40Rows.map Grid.ofRows
private theorem box36647_0_gram169_run40_eq : (box36647_0_gram169_run32.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154)) = box36647_0_gram169_run40 := by decide +kernel

private def box36647_0_gram169_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run40.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a0215021))).map Grid.toRows)
private def box36647_0_gram169_run48 : Option (Grid 11) := box36647_0_gram169_run48Rows.map Grid.ofRows
private theorem box36647_0_gram169_run48_eq : (box36647_0_gram169_run40.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a0215021)) = box36647_0_gram169_run48 := by decide +kernel

private def box36647_0_gram169_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run48.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562))).map Grid.toRows)
private def box36647_0_gram169_run56 : Option (Grid 11) := box36647_0_gram169_run56Rows.map Grid.ofRows
private theorem box36647_0_gram169_run56_eq : (box36647_0_gram169_run48.bind (run row36647Orientation.signs 8 0x8240821040a88296429686a5a4954085926492548054a083a3929562)) = box36647_0_gram169_run56 := by decide +kernel

private def box36647_0_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram169_run56.bind (run row36647Orientation.signs 6 0x8240821040a88296429686a5))).map Grid.toRows)
private def box36647_0_gram169_run64 : Option (Grid 11) := box36647_0_gram169_run64Rows.map Grid.ofRows
private theorem box36647_0_gram169_run64_eq : (box36647_0_gram169_run56.bind (run row36647Orientation.signs 6 0x8240821040a88296429686a5)) = box36647_0_gram169_run64 := by decide +kernel

private theorem box36647_0_gram169_run : box36647_0_gram168_left.bind (run row36647Orientation.signs 70 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1a9614296619492549154956292a14251) = box36647_0_gram169_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1a9614296619492549154956292a14251 box36647_0_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1 box36647_0_gram169_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a9 box36647_0_gram169_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a56194925491542154 box36647_0_gram169_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a96185413120 box36647_0_gram169_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154 box36647_0_gram169_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a0215021 box36647_0_gram169_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x8240821040a88296429686a5a4954085926492548054a083a3929562 box36647_0_gram169_run56_eq (box36647_0_gram169_run64_eq))))))))

def box36647_0_gram169 : Tree 11 := .close 70 0x8240821040a88296429686a5a4954085926492548054a083a3929562954293a14081a96140518041a02150213120321085a981a94296985492549154215495626152954292a1a9618541312081a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194985492549154956292a1a9614296619492549154956292a14251
private theorem box36647_0_gram169_checked : box36647_0_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram169_run (by decide +kernel)

private def box36647_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram168_right.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194a964925491549562a45292a14251))).map Grid.toRows)
private def box36647_0_gram170_run0 : Option (Grid 11) := box36647_0_gram170_run0Rows.map Grid.ofRows
private theorem box36647_0_gram170_run0_eq : (box36647_0_gram168_right.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194a964925491549562a45292a14251)) = box36647_0_gram170_run0 := by decide +kernel

private def box36647_0_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run0.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a94296))).map Grid.toRows)
private def box36647_0_gram170_run8 : Option (Grid 11) := box36647_0_gram170_run8Rows.map Grid.ofRows
private theorem box36647_0_gram170_run8_eq : (box36647_0_gram170_run0.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a94296)) = box36647_0_gram170_run8 := by decide +kernel

private def box36647_0_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run8.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152))).map Grid.toRows)
private def box36647_0_gram170_run16 : Option (Grid 11) := box36647_0_gram170_run16Rows.map Grid.ofRows
private theorem box36647_0_gram170_run16_eq : (box36647_0_gram170_run8.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152)) = box36647_0_gram170_run16 := by decide +kernel

private def box36647_0_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run16.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6))).map Grid.toRows)
private def box36647_0_gram170_run24 : Option (Grid 11) := box36647_0_gram170_run24Rows.map Grid.ofRows
private theorem box36647_0_gram170_run24_eq : (box36647_0_gram170_run16.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6)) = box36647_0_gram170_run24 := by decide +kernel

private def box36647_0_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run24.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a982964296749592649854825491542154))).map Grid.toRows)
private def box36647_0_gram170_run32 : Option (Grid 11) := box36647_0_gram170_run32Rows.map Grid.ofRows
private theorem box36647_0_gram170_run32_eq : (box36647_0_gram170_run24.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a982964296749592649854825491542154)) = box36647_0_gram170_run32 := by decide +kernel

private def box36647_0_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run32.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9))).map Grid.toRows)
private def box36647_0_gram170_run40 : Option (Grid 11) := box36647_0_gram170_run40Rows.map Grid.ofRows
private theorem box36647_0_gram170_run40_eq : (box36647_0_gram170_run32.bind (run row36647Orientation.signs 8 0x508480548073874270425042408140518041502185a981a9)) = box36647_0_gram170_run40 := by decide +kernel

private def box36647_0_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram170_run40.bind (run row36647Orientation.signs 4 0x5084805480738742))).map Grid.toRows)
private def box36647_0_gram170_run48 : Option (Grid 11) := box36647_0_gram170_run48Rows.map Grid.ofRows
private theorem box36647_0_gram170_run48_eq : (box36647_0_gram170_run40.bind (run row36647Orientation.signs 4 0x5084805480738742)) = box36647_0_gram170_run48 := by decide +kernel

private theorem box36647_0_gram170_run : box36647_0_gram168_right.bind (run row36647Orientation.signs 52 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194a964925491549562a45292a14251) = box36647_0_gram170_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194a964925491549562a45292a14251 box36647_0_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a94296 box36647_0_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152 box36647_0_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6 box36647_0_gram170_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x508480548073874270425042408140518041502185a981a982964296749592649854825491542154 box36647_0_gram170_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x508480548073874270425042408140518041502185a981a9 box36647_0_gram170_run40_eq (box36647_0_gram170_run48_eq))))))

def box36647_0_gram170 : Tree 11 := .close 52 0x508480548073874270425042408140518041502185a981a9829642967495926498548254915421549562954292a1a9614251854181a985a6429686a5619492549154215495626152954292a1a9614251854181a921a942966194a964925491549562a45292a14251
private theorem box36647_0_gram170_checked : box36647_0_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram168_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram170_run (by decide +kernel)

def box36647_0_gram168 : Tree 11 := .split 11 0x42969154956292a1a9649864915485a6a49686949564 4 5 (51577403264202) box36647_0_gram169 box36647_0_gram170
private theorem box36647_0_gram168_checked : box36647_0_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram167_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram168_run box36647_0_gram168_left_eq box36647_0_gram168_right_eq box36647_0_gram169_checked box36647_0_gram170_checked

private def box36647_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram167_right.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194a964a4524265429692a19154a9649564))).map Grid.toRows)
private def box36647_0_gram171_run0 : Option (Grid 11) := box36647_0_gram171_run0Rows.map Grid.ofRows
private theorem box36647_0_gram171_run0_eq : (box36647_0_gram167_right.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194a964a4524265429692a19154a9649564)) = box36647_0_gram171_run0 := by decide +kernel

private def box36647_0_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram171_run0.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194))).map Grid.toRows)
private def box36647_0_gram171_run8 : Option (Grid 11) := box36647_0_gram171_run8Rows.map Grid.ofRows
private theorem box36647_0_gram171_run8_eq : (box36647_0_gram171_run0.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194)) = box36647_0_gram171_run8 := by decide +kernel

private def box36647_0_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram171_run8.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a9))).map Grid.toRows)
private def box36647_0_gram171_run16 : Option (Grid 11) := box36647_0_gram171_run16Rows.map Grid.ofRows
private theorem box36647_0_gram171_run16_eq : (box36647_0_gram171_run8.bind (run row36647Orientation.signs 8 0x5264546264526542425121a94296a26592546542a961425121a9)) = box36647_0_gram171_run16 := by decide +kernel

private def box36647_0_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram171_run16.bind (run row36647Orientation.signs 5 0x52645462645265424251))).map Grid.toRows)
private def box36647_0_gram171_run24 : Option (Grid 11) := box36647_0_gram171_run24Rows.map Grid.ofRows
private theorem box36647_0_gram171_run24_eq : (box36647_0_gram171_run16.bind (run row36647Orientation.signs 5 0x52645462645265424251)) = box36647_0_gram171_run24 := by decide +kernel

private theorem box36647_0_gram171_run : box36647_0_gram167_right.bind (run row36647Orientation.signs 29 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194a964a4524265429692a19154a9649564) = box36647_0_gram171_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194a964a4524265429692a19154a9649564 box36647_0_gram171_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194 box36647_0_gram171_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5264546264526542425121a94296a26592546542a961425121a9 box36647_0_gram171_run16_eq (box36647_0_gram171_run24_eq)))

def box36647_0_gram171 : Tree 11 := .close 29 0x5264546264526542425121a94296a26592546542a961425121a94296619492549154956292a1a9616194a964a4524265429692a19154a9649564
private theorem box36647_0_gram171_checked : box36647_0_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram167_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram171_run (by decide +kernel)

def box36647_0_gram167 : Tree 11 := .split 5 0xa0626152425121a5a265 4 6 (-168634836135958) box36647_0_gram168 box36647_0_gram171
private theorem box36647_0_gram167_checked : box36647_0_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram166_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram167_run box36647_0_gram167_left_eq box36647_0_gram167_right_eq box36647_0_gram168_checked box36647_0_gram171_checked

private def box36647_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram166_right.bind (run row36647Orientation.signs 8 0x92a1927676a59154a7526152425195a621a5a265))).map Grid.toRows)
private def box36647_0_gram172_run0 : Option (Grid 11) := box36647_0_gram172_run0Rows.map Grid.ofRows
private theorem box36647_0_gram172_run0_eq : (box36647_0_gram166_right.bind (run row36647Orientation.signs 8 0x92a1927676a59154a7526152425195a621a5a265)) = box36647_0_gram172_run0 := by decide +kernel

private def box36647_0_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram172_run0.bind (run row36647Orientation.signs 2 0x92a19276))).map Grid.toRows)
private def box36647_0_gram172_run8 : Option (Grid 11) := box36647_0_gram172_run8Rows.map Grid.ofRows
private theorem box36647_0_gram172_run8_eq : (box36647_0_gram172_run0.bind (run row36647Orientation.signs 2 0x92a19276)) = box36647_0_gram172_run8 := by decide +kernel

private theorem box36647_0_gram172_run : box36647_0_gram166_right.bind (run row36647Orientation.signs 10 0x92a1927676a59154a7526152425195a621a5a265) = box36647_0_gram172_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x92a1927676a59154a7526152425195a621a5a265 box36647_0_gram172_run0_eq (box36647_0_gram172_run8_eq)

private def box36647_0_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram172_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram172_left : Option (Grid 11) := box36647_0_gram172_leftRows.map Grid.ofRows
private theorem box36647_0_gram172_left_eq : splitChild? row36647Orientation.signs box36647_0_gram172_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram172_left := by decide +kernel

private def box36647_0_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram172_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram172_right : Option (Grid 11) := box36647_0_gram172_rightRows.map Grid.ofRows
private theorem box36647_0_gram172_right_eq : splitChild? row36647Orientation.signs box36647_0_gram172_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram172_right := by decide +kernel

private def box36647_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram172_left.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a96491547154a452a49674964296746595648654))).map Grid.toRows)
private def box36647_0_gram173_run0 : Option (Grid 11) := box36647_0_gram173_run0Rows.map Grid.ofRows
private theorem box36647_0_gram173_run0_eq : (box36647_0_gram172_left.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a96491547154a452a49674964296746595648654)) = box36647_0_gram173_run0 := by decide +kernel

private def box36647_0_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run0.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a9649154))).map Grid.toRows)
private def box36647_0_gram173_run8 : Option (Grid 11) := box36647_0_gram173_run8Rows.map Grid.ofRows
private theorem box36647_0_gram173_run8_eq : (box36647_0_gram173_run0.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a9649154)) = box36647_0_gram173_run8 := by decide +kernel

private def box36647_0_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run8.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562))).map Grid.toRows)
private def box36647_0_gram173_run16 : Option (Grid 11) := box36647_0_gram173_run16Rows.map Grid.ofRows
private theorem box36647_0_gram173_run16_eq : (box36647_0_gram173_run8.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562)) = box36647_0_gram173_run16 := by decide +kernel

private def box36647_0_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run16.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6))).map Grid.toRows)
private def box36647_0_gram173_run24 : Option (Grid 11) := box36647_0_gram173_run24Rows.map Grid.ofRows
private theorem box36647_0_gram173_run24_eq : (box36647_0_gram173_run16.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6)) = box36647_0_gram173_run24 := by decide +kernel

private def box36647_0_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run24.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152))).map Grid.toRows)
private def box36647_0_gram173_run32 : Option (Grid 11) := box36647_0_gram173_run32Rows.map Grid.ofRows
private theorem box36647_0_gram173_run32_eq : (box36647_0_gram173_run24.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152)) = box36647_0_gram173_run32 := by decide +kernel

private def box36647_0_gram173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run32.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a9))).map Grid.toRows)
private def box36647_0_gram173_run40 : Option (Grid 11) := box36647_0_gram173_run40Rows.map Grid.ofRows
private theorem box36647_0_gram173_run40_eq : (box36647_0_gram173_run32.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a9)) = box36647_0_gram173_run40 := by decide +kernel

private def box36647_0_gram173_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run40.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2))).map Grid.toRows)
private def box36647_0_gram173_run48 : Option (Grid 11) := box36647_0_gram173_run48Rows.map Grid.ofRows
private theorem box36647_0_gram173_run48_eq : (box36647_0_gram173_run40.bind (run row36647Orientation.signs 8 0x821081a9829686a5a195985492549154805491a2)) = box36647_0_gram173_run48 := by decide +kernel

private def box36647_0_gram173_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram173_run48.bind (run row36647Orientation.signs 2 0x821081a9))).map Grid.toRows)
private def box36647_0_gram173_run56 : Option (Grid 11) := box36647_0_gram173_run56Rows.map Grid.ofRows
private theorem box36647_0_gram173_run56_eq : (box36647_0_gram173_run48.bind (run row36647Orientation.signs 2 0x821081a9)) = box36647_0_gram173_run56 := by decide +kernel

private theorem box36647_0_gram173_run : box36647_0_gram172_left.bind (run row36647Orientation.signs 58 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a96491547154a452a49674964296746595648654) = box36647_0_gram173_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a96491547154a452a49674964296746595648654 box36647_0_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a9649154 box36647_0_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562 box36647_0_gram173_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6 box36647_0_gram173_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152 box36647_0_gram173_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a9 box36647_0_gram173_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x821081a9829686a5a195985492549154805491a2 box36647_0_gram173_run48_eq (box36647_0_gram173_run56_eq)))))))

def box36647_0_gram173 : Tree 11 := .close 58 0x821081a9829686a5a195985492549154805491a2956292a14081a96140518041502185a981a9619498549154215491a295626152954292a1a961854185a981a921a985a6429661949864a254915491a2a4929562615292a1a961425121a96175a96491547154a452a49674964296746595648654
private theorem box36647_0_gram173_checked : box36647_0_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram172_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram173_run (by decide +kernel)

private def box36647_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram172_right.bind (run row36647Orientation.signs 7 0x42969264429692a1a9616194a964))).map Grid.toRows)
private def box36647_0_gram174_run0 : Option (Grid 11) := box36647_0_gram174_run0Rows.map Grid.ofRows
private theorem box36647_0_gram174_run0_eq : (box36647_0_gram172_right.bind (run row36647Orientation.signs 7 0x42969264429692a1a9616194a964)) = box36647_0_gram174_run0 := by decide +kernel

private theorem box36647_0_gram174_run : box36647_0_gram172_right.bind (run row36647Orientation.signs 7 0x42969264429692a1a9616194a964) = box36647_0_gram174_run0 :=
  box36647_0_gram174_run0_eq

def box36647_0_gram174 : Tree 11 := .close 7 0x42969264429692a1a9616194a964
private theorem box36647_0_gram174_checked : box36647_0_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram172_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram174_run (by decide +kernel)

def box36647_0_gram172 : Tree 11 := .split 10 0x92a1927676a59154a7526152425195a621a5a265 4 6 (-168634836135958) box36647_0_gram173 box36647_0_gram174
private theorem box36647_0_gram172_checked : box36647_0_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram166_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram172_run box36647_0_gram172_left_eq box36647_0_gram172_right_eq box36647_0_gram173_checked box36647_0_gram174_checked

def box36647_0_gram166 : Tree 11 := .split 1 0x4051 5 6 (168634836135957) box36647_0_gram167 box36647_0_gram172
private theorem box36647_0_gram166_checked : box36647_0_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram166_run box36647_0_gram166_left_eq box36647_0_gram166_right_eq box36647_0_gram167_checked box36647_0_gram172_checked

private def box36647_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram165_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_0_gram175_run0 : Option (Grid 11) := box36647_0_gram175_run0Rows.map Grid.ofRows
private theorem box36647_0_gram175_run0_eq : (box36647_0_gram165_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_0_gram175_run0 := by decide +kernel

private theorem box36647_0_gram175_run : box36647_0_gram165_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_0_gram175_run0 :=
  box36647_0_gram175_run0_eq

private def box36647_0_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram175_run0 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram175_left : Option (Grid 11) := box36647_0_gram175_leftRows.map Grid.ofRows
private theorem box36647_0_gram175_left_eq : splitChild? row36647Orientation.signs box36647_0_gram175_run0 0 0 5 6 (168634836135957) false = box36647_0_gram175_left := by decide +kernel

private def box36647_0_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram175_run0 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram175_right : Option (Grid 11) := box36647_0_gram175_rightRows.map Grid.ofRows
private theorem box36647_0_gram175_right_eq : splitChild? row36647Orientation.signs box36647_0_gram175_run0 0 0 5 6 (168634836135957) true = box36647_0_gram175_right := by decide +kernel

private def box36647_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram175_left.bind (run row36647Orientation.signs 6 0x745171a26152425121a5a265))).map Grid.toRows)
private def box36647_0_gram176_run0 : Option (Grid 11) := box36647_0_gram176_run0Rows.map Grid.ofRows
private theorem box36647_0_gram176_run0_eq : (box36647_0_gram175_left.bind (run row36647Orientation.signs 6 0x745171a26152425121a5a265)) = box36647_0_gram176_run0 := by decide +kernel

private theorem box36647_0_gram176_run : box36647_0_gram175_left.bind (run row36647Orientation.signs 6 0x745171a26152425121a5a265) = box36647_0_gram176_run0 :=
  box36647_0_gram176_run0_eq

private def box36647_0_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram176_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram176_left : Option (Grid 11) := box36647_0_gram176_leftRows.map Grid.ofRows
private theorem box36647_0_gram176_left_eq : splitChild? row36647Orientation.signs box36647_0_gram176_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram176_left := by decide +kernel

private def box36647_0_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram176_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram176_right : Option (Grid 11) := box36647_0_gram176_rightRows.map Grid.ofRows
private theorem box36647_0_gram176_right_eq : splitChild? row36647Orientation.signs box36647_0_gram176_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram176_right := by decide +kernel

private def box36647_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram176_left.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154a45285a642a6a4967496986495648654))).map Grid.toRows)
private def box36647_0_gram177_run0 : Option (Grid 11) := box36647_0_gram177_run0Rows.map Grid.ofRows
private theorem box36647_0_gram177_run0_eq : (box36647_0_gram176_left.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154a45285a642a6a4967496986495648654)) = box36647_0_gram177_run0 := by decide +kernel

private def box36647_0_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run0.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154))).map Grid.toRows)
private def box36647_0_gram177_run8 : Option (Grid 11) := box36647_0_gram177_run8Rows.map Grid.ofRows
private theorem box36647_0_gram177_run8_eq : (box36647_0_gram177_run0.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154)) = box36647_0_gram177_run8 := by decide +kernel

private def box36647_0_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run8.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a961))).map Grid.toRows)
private def box36647_0_gram177_run16 : Option (Grid 11) := box36647_0_gram177_run16Rows.map Grid.ofRows
private theorem box36647_0_gram177_run16_eq : (box36647_0_gram177_run8.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a961)) = box36647_0_gram177_run16 := by decide +kernel

private def box36647_0_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run16.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a964))).map Grid.toRows)
private def box36647_0_gram177_run24 : Option (Grid 11) := box36647_0_gram177_run24Rows.map Grid.ofRows
private theorem box36647_0_gram177_run24_eq : (box36647_0_gram177_run16.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a964)) = box36647_0_gram177_run24 := by decide +kernel

private def box36647_0_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run24.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a96185413120))).map Grid.toRows)
private def box36647_0_gram177_run32 : Option (Grid 11) := box36647_0_gram177_run32Rows.map Grid.ofRows
private theorem box36647_0_gram177_run32_eq : (box36647_0_gram177_run24.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a96185413120)) = box36647_0_gram177_run32 := by decide +kernel

private def box36647_0_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run32.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154))).map Grid.toRows)
private def box36647_0_gram177_run40 : Option (Grid 11) := box36647_0_gram177_run40Rows.map Grid.ofRows
private theorem box36647_0_gram177_run40_eq : (box36647_0_gram177_run32.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154)) = box36647_0_gram177_run40 := by decide +kernel

private def box36647_0_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run40.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a5))).map Grid.toRows)
private def box36647_0_gram177_run48 : Option (Grid 11) := box36647_0_gram177_run48Rows.map Grid.ofRows
private theorem box36647_0_gram177_run48_eq : (box36647_0_gram177_run40.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a5)) = box36647_0_gram177_run48 := by decide +kernel

private def box36647_0_gram177_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run48.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a1))).map Grid.toRows)
private def box36647_0_gram177_run56 : Option (Grid 11) := box36647_0_gram177_run56Rows.map Grid.ofRows
private theorem box36647_0_gram177_run56_eq : (box36647_0_gram177_run48.bind (run row36647Orientation.signs 8 0x32103176719532a463846184a4924382637243729562a4526152954292a1)) = box36647_0_gram177_run56 := by decide +kernel

private def box36647_0_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram177_run56.bind (run row36647Orientation.signs 7 0x32103176719532a463846184a492))).map Grid.toRows)
private def box36647_0_gram177_run64 : Option (Grid 11) := box36647_0_gram177_run64Rows.map Grid.ofRows
private theorem box36647_0_gram177_run64_eq : (box36647_0_gram177_run56.bind (run row36647Orientation.signs 7 0x32103176719532a463846184a492)) = box36647_0_gram177_run64 := by decide +kernel

private theorem box36647_0_gram177_run : box36647_0_gram176_left.bind (run row36647Orientation.signs 71 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154a45285a642a6a4967496986495648654) = box36647_0_gram177_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154a45285a642a6a4967496986495648654 box36647_0_gram177_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154 box36647_0_gram177_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a961 box36647_0_gram177_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a964 box36647_0_gram177_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a96185413120 box36647_0_gram177_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154 box36647_0_gram177_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a5 box36647_0_gram177_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x32103176719532a463846184a4924382637243729562a4526152954292a1 box36647_0_gram177_run56_eq (box36647_0_gram177_run64_eq))))))))

def box36647_0_gram177 : Tree 11 := .close 71 0x32103176719532a463846184a4924382637243729562a4526152954292a176913120321081a982964296927686a571957694618498649264825491548154215491a29562954292a1a9618541312081a921a985a674964296927686a5a96486549154a4929562a452615292a1a9614251854181a921a942a57694a9649154a45285a642a6a4967496986495648654
private theorem box36647_0_gram177_checked : box36647_0_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram176_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram177_run (by decide +kernel)

private def box36647_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram176_right.bind (run row36647Orientation.signs 8 0x429692767694926492a1a96142969154956292a1a964))).map Grid.toRows)
private def box36647_0_gram178_run0 : Option (Grid 11) := box36647_0_gram178_run0Rows.map Grid.ofRows
private theorem box36647_0_gram178_run0_eq : (box36647_0_gram176_right.bind (run row36647Orientation.signs 8 0x429692767694926492a1a96142969154956292a1a964)) = box36647_0_gram178_run0 := by decide +kernel

private def box36647_0_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram178_run0.bind (run row36647Orientation.signs 3 0x429692767694))).map Grid.toRows)
private def box36647_0_gram178_run8 : Option (Grid 11) := box36647_0_gram178_run8Rows.map Grid.ofRows
private theorem box36647_0_gram178_run8_eq : (box36647_0_gram178_run0.bind (run row36647Orientation.signs 3 0x429692767694)) = box36647_0_gram178_run8 := by decide +kernel

private theorem box36647_0_gram178_run : box36647_0_gram176_right.bind (run row36647Orientation.signs 11 0x429692767694926492a1a96142969154956292a1a964) = box36647_0_gram178_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692767694926492a1a96142969154956292a1a964 box36647_0_gram178_run0_eq (box36647_0_gram178_run8_eq)

def box36647_0_gram178 : Tree 11 := .close 11 0x429692767694926492a1a96142969154956292a1a964
private theorem box36647_0_gram178_checked : box36647_0_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram176_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram178_run (by decide +kernel)

def box36647_0_gram176 : Tree 11 := .split 6 0x745171a26152425121a5a265 4 6 (-168634836135958) box36647_0_gram177 box36647_0_gram178
private theorem box36647_0_gram176_checked : box36647_0_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram175_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram176_run box36647_0_gram176_left_eq box36647_0_gram176_right_eq box36647_0_gram177_checked box36647_0_gram178_checked

private def box36647_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram175_right.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a14251429795a6927621a57465a265915495627652))).map Grid.toRows)
private def box36647_0_gram179_run0 : Option (Grid 11) := box36647_0_gram179_run0Rows.map Grid.ofRows
private theorem box36647_0_gram179_run0_eq : (box36647_0_gram175_right.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a14251429795a6927621a57465a265915495627652)) = box36647_0_gram179_run0 := by decide +kernel

private def box36647_0_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run0.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a142514297))).map Grid.toRows)
private def box36647_0_gram179_run8 : Option (Grid 11) := box36647_0_gram179_run8Rows.map Grid.ofRows
private theorem box36647_0_gram179_run8_eq : (box36647_0_gram179_run0.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a142514297)) = box36647_0_gram179_run8 := by decide +kernel

private def box36647_0_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run8.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964))).map Grid.toRows)
private def box36647_0_gram179_run16 : Option (Grid 11) := box36647_0_gram179_run16Rows.map Grid.ofRows
private theorem box36647_0_gram179_run16_eq : (box36647_0_gram179_run8.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964)) = box36647_0_gram179_run16 := by decide +kernel

private def box36647_0_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run16.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562))).map Grid.toRows)
private def box36647_0_gram179_run24 : Option (Grid 11) := box36647_0_gram179_run24Rows.map Grid.ofRows
private theorem box36647_0_gram179_run24_eq : (box36647_0_gram179_run16.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562)) = box36647_0_gram179_run24 := by decide +kernel

private def box36647_0_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run24.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a9429542))).map Grid.toRows)
private def box36647_0_gram179_run32 : Option (Grid 11) := box36647_0_gram179_run32Rows.map Grid.ofRows
private theorem box36647_0_gram179_run32_eq : (box36647_0_gram179_run24.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a9429542)) = box36647_0_gram179_run32 := by decide +kernel

private def box36647_0_gram179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run32.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296))).map Grid.toRows)
private def box36647_0_gram179_run40 : Option (Grid 11) := box36647_0_gram179_run40Rows.map Grid.ofRows
private theorem box36647_0_gram179_run40_eq : (box36647_0_gram179_run32.bind (run row36647Orientation.signs 8 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296)) = box36647_0_gram179_run40 := by decide +kernel

private def box36647_0_gram179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run40.bind (run row36647Orientation.signs 8 0x217676a5a795729571956195915454929562))).map Grid.toRows)
private def box36647_0_gram179_run48 : Option (Grid 11) := box36647_0_gram179_run48Rows.map Grid.ofRows
private theorem box36647_0_gram179_run48_eq : (box36647_0_gram179_run40.bind (run row36647Orientation.signs 8 0x217676a5a795729571956195915454929562)) = box36647_0_gram179_run48 := by decide +kernel

private def box36647_0_gram179_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram179_run48.bind (run row36647Orientation.signs 1 0x2176))).map Grid.toRows)
private def box36647_0_gram179_run56 : Option (Grid 11) := box36647_0_gram179_run56Rows.map Grid.ofRows
private theorem box36647_0_gram179_run56_eq : (box36647_0_gram179_run48.bind (run row36647Orientation.signs 1 0x2176)) = box36647_0_gram179_run56 := by decide +kernel

private theorem box36647_0_gram179_run : box36647_0_gram175_right.bind (run row36647Orientation.signs 57 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a14251429795a6927621a57465a265915495627652) = box36647_0_gram179_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a14251429795a6927621a57465a265915495627652 box36647_0_gram179_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a142514297 box36647_0_gram179_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964 box36647_0_gram179_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562 box36647_0_gram179_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a9429542 box36647_0_gram179_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296 box36647_0_gram179_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x217676a5a795729571956195915454929562 box36647_0_gram179_run48_eq (box36647_0_gram179_run56_eq)))))))

def box36647_0_gram179 : Tree 11 := .close 57 0x217676a5a7957295719561959154549295626152a942954292a1a791425121a94296a1957195915491a29562a452a942954292a1a96142966175a964915471549562a45292a1745174964296927676a5a964915471a2a752a452615292a14251429795a6927621a57465a265915495627652
private theorem box36647_0_gram179_checked : box36647_0_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram175_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram179_run (by decide +kernel)

def box36647_0_gram175 : Tree 11 := .split 1 0x9154 5 6 (168634836135957) box36647_0_gram176 box36647_0_gram179
private theorem box36647_0_gram175_checked : box36647_0_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram165_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram175_run box36647_0_gram175_left_eq box36647_0_gram175_right_eq box36647_0_gram176_checked box36647_0_gram179_checked

def box36647_0_gram165 : Tree 11 := .split 1 0xa496 4 5 (64583784694397) box36647_0_gram166 box36647_0_gram175
private theorem box36647_0_gram165_checked : box36647_0_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram164_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram165_run box36647_0_gram165_left_eq box36647_0_gram165_right_eq box36647_0_gram166_checked box36647_0_gram175_checked

private def box36647_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram164_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram180_run0 : Option (Grid 11) := box36647_0_gram180_run0Rows.map Grid.ofRows
private theorem box36647_0_gram180_run0_eq : (box36647_0_gram164_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram180_run0 := by decide +kernel

private theorem box36647_0_gram180_run : box36647_0_gram164_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_0_gram180_run0 :=
  box36647_0_gram180_run0_eq

private def box36647_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram180_run0 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram180_left : Option (Grid 11) := box36647_0_gram180_leftRows.map Grid.ofRows
private theorem box36647_0_gram180_left_eq : splitChild? row36647Orientation.signs box36647_0_gram180_run0 0 0 4 5 (64583784694397) false = box36647_0_gram180_left := by decide +kernel

private def box36647_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram180_run0 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram180_right : Option (Grid 11) := box36647_0_gram180_rightRows.map Grid.ofRows
private theorem box36647_0_gram180_right_eq : splitChild? row36647Orientation.signs box36647_0_gram180_run0 0 0 4 5 (64583784694397) true = box36647_0_gram180_right := by decide +kernel

private def box36647_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram180_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram181_run0 : Option (Grid 11) := box36647_0_gram181_run0Rows.map Grid.ofRows
private theorem box36647_0_gram181_run0_eq : (box36647_0_gram180_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram181_run0 := by decide +kernel

private theorem box36647_0_gram181_run : box36647_0_gram180_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram181_run0 :=
  box36647_0_gram181_run0_eq

private def box36647_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram181_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram181_left : Option (Grid 11) := box36647_0_gram181_leftRows.map Grid.ofRows
private theorem box36647_0_gram181_left_eq : splitChild? row36647Orientation.signs box36647_0_gram181_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram181_left := by decide +kernel

private def box36647_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram181_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram181_right : Option (Grid 11) := box36647_0_gram181_rightRows.map Grid.ofRows
private theorem box36647_0_gram181_right_eq : splitChild? row36647Orientation.signs box36647_0_gram181_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram181_right := by decide +kernel

private theorem box36647_0_gram182_run : box36647_0_gram181_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram181_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram181_left

private def box36647_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram181_left 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram182_left : Option (Grid 11) := box36647_0_gram182_leftRows.map Grid.ofRows
private theorem box36647_0_gram182_left_eq : splitChild? row36647Orientation.signs box36647_0_gram181_left 0 0 5 6 (168634836135957) false = box36647_0_gram182_left := by decide +kernel

private def box36647_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram181_left 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram182_right : Option (Grid 11) := box36647_0_gram182_rightRows.map Grid.ofRows
private theorem box36647_0_gram182_right_eq : splitChild? row36647Orientation.signs box36647_0_gram181_left 0 0 5 6 (168634836135957) true = box36647_0_gram182_right := by decide +kernel

private def box36647_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram182_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265))).map Grid.toRows)
private def box36647_0_gram183_run0 : Option (Grid 11) := box36647_0_gram183_run0Rows.map Grid.ofRows
private theorem box36647_0_gram183_run0_eq : (box36647_0_gram182_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265)) = box36647_0_gram183_run0 := by decide +kernel

private theorem box36647_0_gram183_run : box36647_0_gram182_left.bind (run row36647Orientation.signs 4 0x654242a6a465a265) = box36647_0_gram183_run0 :=
  box36647_0_gram183_run0_eq

def box36647_0_gram183 : Tree 11 := .close 4 0x654242a6a465a265
private theorem box36647_0_gram183_checked : box36647_0_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram182_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram183_run (by decide +kernel)

private def box36647_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram182_right.bind (run row36647Orientation.signs 8 0x4296927472647462764242514297927621a5a26574627652))).map Grid.toRows)
private def box36647_0_gram184_run0 : Option (Grid 11) := box36647_0_gram184_run0Rows.map Grid.ofRows
private theorem box36647_0_gram184_run0_eq : (box36647_0_gram182_right.bind (run row36647Orientation.signs 8 0x4296927472647462764242514297927621a5a26574627652)) = box36647_0_gram184_run0 := by decide +kernel

private def box36647_0_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram184_run0.bind (run row36647Orientation.signs 4 0x4296927472647462))).map Grid.toRows)
private def box36647_0_gram184_run8 : Option (Grid 11) := box36647_0_gram184_run8Rows.map Grid.ofRows
private theorem box36647_0_gram184_run8_eq : (box36647_0_gram184_run0.bind (run row36647Orientation.signs 4 0x4296927472647462)) = box36647_0_gram184_run8 := by decide +kernel

private theorem box36647_0_gram184_run : box36647_0_gram182_right.bind (run row36647Orientation.signs 12 0x4296927472647462764242514297927621a5a26574627652) = box36647_0_gram184_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x4296927472647462764242514297927621a5a26574627652 box36647_0_gram184_run0_eq (box36647_0_gram184_run8_eq)

def box36647_0_gram184 : Tree 11 := .close 12 0x4296927472647462764242514297927621a5a26574627652
private theorem box36647_0_gram184_checked : box36647_0_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram184_run (by decide +kernel)

def box36647_0_gram182 : Tree 11 := .split 0 0x0 5 6 (168634836135957) box36647_0_gram183 box36647_0_gram184
private theorem box36647_0_gram182_checked : box36647_0_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram182_run box36647_0_gram182_left_eq box36647_0_gram182_right_eq box36647_0_gram183_checked box36647_0_gram184_checked

private def box36647_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram181_right.bind (run row36647Orientation.signs 4 0x4265654242977462))).map Grid.toRows)
private def box36647_0_gram185_run0 : Option (Grid 11) := box36647_0_gram185_run0Rows.map Grid.ofRows
private theorem box36647_0_gram185_run0_eq : (box36647_0_gram181_right.bind (run row36647Orientation.signs 4 0x4265654242977462)) = box36647_0_gram185_run0 := by decide +kernel

private theorem box36647_0_gram185_run : box36647_0_gram181_right.bind (run row36647Orientation.signs 4 0x4265654242977462) = box36647_0_gram185_run0 :=
  box36647_0_gram185_run0_eq

def box36647_0_gram185 : Tree 11 := .close 4 0x4265654242977462
private theorem box36647_0_gram185_checked : box36647_0_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram181_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram185_run (by decide +kernel)

def box36647_0_gram181 : Tree 11 := .split 1 0x4251 4 6 (-116609310415178) box36647_0_gram182 box36647_0_gram185
private theorem box36647_0_gram181_checked : box36647_0_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram180_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram181_run box36647_0_gram181_left_eq box36647_0_gram181_right_eq box36647_0_gram182_checked box36647_0_gram185_checked

private def box36647_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram180_right.bind (run row36647Orientation.signs 3 0x619491544251))).map Grid.toRows)
private def box36647_0_gram186_run0 : Option (Grid 11) := box36647_0_gram186_run0Rows.map Grid.ofRows
private theorem box36647_0_gram186_run0_eq : (box36647_0_gram180_right.bind (run row36647Orientation.signs 3 0x619491544251)) = box36647_0_gram186_run0 := by decide +kernel

private theorem box36647_0_gram186_run : box36647_0_gram180_right.bind (run row36647Orientation.signs 3 0x619491544251) = box36647_0_gram186_run0 :=
  box36647_0_gram186_run0_eq

private def box36647_0_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram186_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram186_left : Option (Grid 11) := box36647_0_gram186_leftRows.map Grid.ofRows
private theorem box36647_0_gram186_left_eq : splitChild? row36647Orientation.signs box36647_0_gram186_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram186_left := by decide +kernel

private def box36647_0_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram186_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram186_right : Option (Grid 11) := box36647_0_gram186_rightRows.map Grid.ofRows
private theorem box36647_0_gram186_right_eq : splitChild? row36647Orientation.signs box36647_0_gram186_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram186_right := by decide +kernel

private def box36647_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram186_left.bind (run row36647Orientation.signs 8 0x62949264425121a94296a265a9649254a4526542429692a19154a9649564))).map Grid.toRows)
private def box36647_0_gram187_run0 : Option (Grid 11) := box36647_0_gram187_run0Rows.map Grid.ofRows
private theorem box36647_0_gram187_run0_eq : (box36647_0_gram186_left.bind (run row36647Orientation.signs 8 0x62949264425121a94296a265a9649254a4526542429692a19154a9649564)) = box36647_0_gram187_run0 := by decide +kernel

private def box36647_0_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram187_run0.bind (run row36647Orientation.signs 7 0x62949264425121a94296a265a964))).map Grid.toRows)
private def box36647_0_gram187_run8 : Option (Grid 11) := box36647_0_gram187_run8Rows.map Grid.ofRows
private theorem box36647_0_gram187_run8_eq : (box36647_0_gram187_run0.bind (run row36647Orientation.signs 7 0x62949264425121a94296a265a964)) = box36647_0_gram187_run8 := by decide +kernel

private theorem box36647_0_gram187_run : box36647_0_gram186_left.bind (run row36647Orientation.signs 15 0x62949264425121a94296a265a9649254a4526542429692a19154a9649564) = box36647_0_gram187_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x62949264425121a94296a265a9649254a4526542429692a19154a9649564 box36647_0_gram187_run0_eq (box36647_0_gram187_run8_eq)

def box36647_0_gram187 : Tree 11 := .close 15 0x62949264425121a94296a265a9649254a4526542429692a19154a9649564
private theorem box36647_0_gram187_checked : box36647_0_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram186_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram187_run (by decide +kernel)

private def box36647_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram186_right.bind (run row36647Orientation.signs 8 0x7462764242514297927621767694617471547462))).map Grid.toRows)
private def box36647_0_gram188_run0 : Option (Grid 11) := box36647_0_gram188_run0Rows.map Grid.ofRows
private theorem box36647_0_gram188_run0_eq : (box36647_0_gram186_right.bind (run row36647Orientation.signs 8 0x7462764242514297927621767694617471547462)) = box36647_0_gram188_run0 := by decide +kernel

private def box36647_0_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram188_run0.bind (run row36647Orientation.signs 2 0x74627642))).map Grid.toRows)
private def box36647_0_gram188_run8 : Option (Grid 11) := box36647_0_gram188_run8Rows.map Grid.ofRows
private theorem box36647_0_gram188_run8_eq : (box36647_0_gram188_run0.bind (run row36647Orientation.signs 2 0x74627642)) = box36647_0_gram188_run8 := by decide +kernel

private theorem box36647_0_gram188_run : box36647_0_gram186_right.bind (run row36647Orientation.signs 10 0x7462764242514297927621767694617471547462) = box36647_0_gram188_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x7462764242514297927621767694617471547462 box36647_0_gram188_run0_eq (box36647_0_gram188_run8_eq)

def box36647_0_gram188 : Tree 11 := .close 10 0x7462764242514297927621767694617471547462
private theorem box36647_0_gram188_checked : box36647_0_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram186_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram188_run (by decide +kernel)

def box36647_0_gram186 : Tree 11 := .split 3 0x619491544251 4 6 (-116609310415178) box36647_0_gram187 box36647_0_gram188
private theorem box36647_0_gram186_checked : box36647_0_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram180_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram186_run box36647_0_gram186_left_eq box36647_0_gram186_right_eq box36647_0_gram187_checked box36647_0_gram188_checked

def box36647_0_gram180 : Tree 11 := .split 1 0x4296 4 5 (64583784694397) box36647_0_gram181 box36647_0_gram186
private theorem box36647_0_gram180_checked : box36647_0_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram164_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram180_run box36647_0_gram180_left_eq box36647_0_gram180_right_eq box36647_0_gram181_checked box36647_0_gram186_checked

def box36647_0_gram164 : Tree 11 := .split 0 0x0 4 6 (-142622073275568) box36647_0_gram165 box36647_0_gram180
theorem box36647_0_gram164_checked : box36647_0_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram102_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram164_run box36647_0_gram164_left_eq box36647_0_gram164_right_eq box36647_0_gram165_checked box36647_0_gram180_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
