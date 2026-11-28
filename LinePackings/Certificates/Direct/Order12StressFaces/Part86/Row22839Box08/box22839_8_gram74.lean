module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

/-! # Gram checks for row 22839 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram36_right.bind (run row22839Orientation.signs 9 0xa154425391435042a5414375425343818451))).map Grid.toRows)
private def box22839_8_gram74_run0 : Option (Grid 12) := box22839_8_gram74_run0Rows.map Grid.ofRows
private theorem box22839_8_gram74_run0_eq : (box22839_8_gram36_right.bind (run row22839Orientation.signs 9 0xa154425391435042a5414375425343818451)) = box22839_8_gram74_run0 := by decide +kernel

private theorem box22839_8_gram74_run : box22839_8_gram36_right.bind (run row22839Orientation.signs 9 0xa154425391435042a5414375425343818451) = box22839_8_gram74_run0 :=
  box22839_8_gram74_run0_eq

private def box22839_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram74_run0 0 0 0 5 (168979340323455) false).map Grid.toRows)
private def box22839_8_gram74_left : Option (Grid 12) := box22839_8_gram74_leftRows.map Grid.ofRows
private theorem box22839_8_gram74_left_eq : splitChild? row22839Orientation.signs box22839_8_gram74_run0 0 0 0 5 (168979340323455) false = box22839_8_gram74_left := by decide +kernel

private def box22839_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram74_run0 0 0 0 5 (168979340323455) true).map Grid.toRows)
private def box22839_8_gram74_right : Option (Grid 12) := box22839_8_gram74_rightRows.map Grid.ofRows
private theorem box22839_8_gram74_right_eq : splitChild? row22839Orientation.signs box22839_8_gram74_run0 0 0 0 5 (168979340323455) true = box22839_8_gram74_right := by decide +kernel

private def box22839_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram74_left.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a154975342539143604275325371405195415021649043908530843021305420321073858475437571949574975497538053604275325432735180514051a54195418531215054205310))).map Grid.toRows)
private def box22839_8_gram75_run0 : Option (Grid 12) := box22839_8_gram75_run0Rows.map Grid.ofRows
private theorem box22839_8_gram75_run0_eq : (box22839_8_gram74_left.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a154975342539143604275325371405195415021649043908530843021305420321073858475437571949574975497538053604275325432735180514051a54195418531215054205310)) = box22839_8_gram75_run0 := by decide +kernel

private def box22839_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram75_run0.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a1549753425391436042))).map Grid.toRows)
private def box22839_8_gram75_run32 : Option (Grid 12) := box22839_8_gram75_run32Rows.map Grid.ofRows
private theorem box22839_8_gram75_run32_eq : (box22839_8_gram75_run0.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a1549753425391436042)) = box22839_8_gram75_run32 := by decide +kernel

private def box22839_8_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram75_run32.bind (run row22839Orientation.signs 25 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a15497534253805391436052))).map Grid.toRows)
private def box22839_8_gram75_run64 : Option (Grid 12) := box22839_8_gram75_run64Rows.map Grid.ofRows
private theorem box22839_8_gram75_run64_eq : (box22839_8_gram75_run32.bind (run row22839Orientation.signs 25 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a15497534253805391436052)) = box22839_8_gram75_run64 := by decide +kernel

private theorem box22839_8_gram75_run : box22839_8_gram74_left.bind (run row22839Orientation.signs 89 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a154975342539143604275325371405195415021649043908530843021305420321073858475437571949574975497538053604275325432735180514051a54195418531215054205310) = box22839_8_gram75_run64 :=
  run_from_eq row22839Orientation.signs 32 57 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a154975342539143604275325371405195415021649043908530843021305420321073858475437571949574975497538053604275325432735180514051a54195418531215054205310 box22839_8_gram75_run0_eq (run_from_eq row22839Orientation.signs 32 25 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a1549753425391436042 box22839_8_gram75_run32_eq (box22839_8_gram75_run64_eq))

def box22839_8_gram75 : Tree 12 := .close 89 0xb0a4b462b052b2a1405164902150a240213054203210a198a098b1a5a095a974987495749754a1549753425380539143605275328571537173514051a5419541502143902150654032402130542053103210a798a1987385847543757194a78498749574a2749754a154975342539143604275325371405195415021649043908530843021305420321073858475437571949574975497538053604275325432735180514051a54195418531215054205310
private theorem box22839_8_gram75_checked : box22839_8_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram75_run (by decide +kernel)

private def box22839_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram74_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_8_gram76_run0 : Option (Grid 12) := box22839_8_gram76_run0Rows.map Grid.ofRows
private theorem box22839_8_gram76_run0_eq : (box22839_8_gram74_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_8_gram76_run0 := by decide +kernel

private theorem box22839_8_gram76_run : box22839_8_gram74_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_8_gram76_run0 :=
  box22839_8_gram76_run0_eq

private def box22839_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram76_run0 0 0 4 5 (183061442184699) false).map Grid.toRows)
private def box22839_8_gram76_left : Option (Grid 12) := box22839_8_gram76_leftRows.map Grid.ofRows
private theorem box22839_8_gram76_left_eq : splitChild? row22839Orientation.signs box22839_8_gram76_run0 0 0 4 5 (183061442184699) false = box22839_8_gram76_left := by decide +kernel

private def box22839_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram76_run0 0 0 4 5 (183061442184699) true).map Grid.toRows)
private def box22839_8_gram76_right : Option (Grid 12) := box22839_8_gram76_rightRows.map Grid.ofRows
private theorem box22839_8_gram76_right_eq : splitChild? row22839Orientation.signs box22839_8_gram76_run0 0 0 4 5 (183061442184699) true = box22839_8_gram76_right := by decide +kernel

private def box22839_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram76_left.bind (run row22839Orientation.signs 19 0xa798809364903240a198987497546042425395416490439032408475a1549143604243514051))).map Grid.toRows)
private def box22839_8_gram77_run0 : Option (Grid 12) := box22839_8_gram77_run0Rows.map Grid.ofRows
private theorem box22839_8_gram77_run0_eq : (box22839_8_gram76_left.bind (run row22839Orientation.signs 19 0xa798809364903240a198987497546042425395416490439032408475a1549143604243514051)) = box22839_8_gram77_run0 := by decide +kernel

private theorem box22839_8_gram77_run : box22839_8_gram76_left.bind (run row22839Orientation.signs 19 0xa798809364903240a198987497546042425395416490439032408475a1549143604243514051) = box22839_8_gram77_run0 :=
  box22839_8_gram77_run0_eq

private def box22839_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram77_run0 0 0 0 5 (188046073312181) false).map Grid.toRows)
private def box22839_8_gram77_left : Option (Grid 12) := box22839_8_gram77_leftRows.map Grid.ofRows
private theorem box22839_8_gram77_left_eq : splitChild? row22839Orientation.signs box22839_8_gram77_run0 0 0 0 5 (188046073312181) false = box22839_8_gram77_left := by decide +kernel

private def box22839_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram77_run0 0 0 0 5 (188046073312181) true).map Grid.toRows)
private def box22839_8_gram77_right : Option (Grid 12) := box22839_8_gram77_rightRows.map Grid.ofRows
private theorem box22839_8_gram77_right_eq : splitChild? row22839Orientation.signs box22839_8_gram77_run0 0 0 0 5 (188046073312181) true = box22839_8_gram77_right := by decide +kernel

private def box22839_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram77_left.bind (run row22839Orientation.signs 32 0x906590539581956065ba85a9a5b6a6b5a97498749574975465939753634260427532a541954164904390a64065403240a198a09898758475a97495749753425380539543914390436042753273514351a0514051a54185315310))).map Grid.toRows)
private def box22839_8_gram78_run0 : Option (Grid 12) := box22839_8_gram78_run0Rows.map Grid.ofRows
private theorem box22839_8_gram78_run0_eq : (box22839_8_gram77_left.bind (run row22839Orientation.signs 32 0x906590539581956065ba85a9a5b6a6b5a97498749574975465939753634260427532a541954164904390a64065403240a198a09898758475a97495749753425380539543914390436042753273514351a0514051a54185315310)) = box22839_8_gram78_run0 := by decide +kernel

private def box22839_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram78_run0.bind (run row22839Orientation.signs 13 0x906590539581956065ba85a9a5b6a6b5a9749874957497546593))).map Grid.toRows)
private def box22839_8_gram78_run32 : Option (Grid 12) := box22839_8_gram78_run32Rows.map Grid.ofRows
private theorem box22839_8_gram78_run32_eq : (box22839_8_gram78_run0.bind (run row22839Orientation.signs 13 0x906590539581956065ba85a9a5b6a6b5a9749874957497546593)) = box22839_8_gram78_run32 := by decide +kernel

private theorem box22839_8_gram78_run : box22839_8_gram77_left.bind (run row22839Orientation.signs 45 0x906590539581956065ba85a9a5b6a6b5a97498749574975465939753634260427532a541954164904390a64065403240a198a09898758475a97495749753425380539543914390436042753273514351a0514051a54185315310) = box22839_8_gram78_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x906590539581956065ba85a9a5b6a6b5a97498749574975465939753634260427532a541954164904390a64065403240a198a09898758475a97495749753425380539543914390436042753273514351a0514051a54185315310 box22839_8_gram78_run0_eq (box22839_8_gram78_run32_eq)

def box22839_8_gram78 : Tree 12 := .close 45 0x906590539581956065ba85a9a5b6a6b5a97498749574975465939753634260427532a541954164904390a64065403240a198a09898758475a97495749753425380539543914390436042753273514351a0514051a54185315310
private theorem box22839_8_gram78_checked : box22839_8_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram78_run (by decide +kernel)

private def box22839_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram77_right.bind (run row22839Orientation.signs 14 0x90539543534190415431403143904310409391439043435140515310))).map Grid.toRows)
private def box22839_8_gram79_run0 : Option (Grid 12) := box22839_8_gram79_run0Rows.map Grid.ofRows
private theorem box22839_8_gram79_run0_eq : (box22839_8_gram77_right.bind (run row22839Orientation.signs 14 0x90539543534190415431403143904310409391439043435140515310)) = box22839_8_gram79_run0 := by decide +kernel

private theorem box22839_8_gram79_run : box22839_8_gram77_right.bind (run row22839Orientation.signs 14 0x90539543534190415431403143904310409391439043435140515310) = box22839_8_gram79_run0 :=
  box22839_8_gram79_run0_eq

def box22839_8_gram79 : Tree 12 := .close 14 0x90539543534190415431403143904310409391439043435140515310
private theorem box22839_8_gram79_checked : box22839_8_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram79_run (by decide +kernel)

def box22839_8_gram77 : Tree 12 := .split 19 0xa798809364903240a198987497546042425395416490439032408475a1549143604243514051 0 5 (188046073312181) box22839_8_gram78 box22839_8_gram79
private theorem box22839_8_gram77_checked : box22839_8_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram77_run box22839_8_gram77_left_eq box22839_8_gram77_right_eq box22839_8_gram78_checked box22839_8_gram79_checked

private def box22839_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram76_right.bind (run row22839Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22839_8_gram80_run0 : Option (Grid 12) := box22839_8_gram80_run0Rows.map Grid.ofRows
private theorem box22839_8_gram80_run0_eq : (box22839_8_gram76_right.bind (run row22839Orientation.signs 1 0x5042)) = box22839_8_gram80_run0 := by decide +kernel

private theorem box22839_8_gram80_run : box22839_8_gram76_right.bind (run row22839Orientation.signs 1 0x5042) = box22839_8_gram80_run0 :=
  box22839_8_gram80_run0_eq

def box22839_8_gram80 : Tree 12 := .close 1 0x5042
private theorem box22839_8_gram80_checked : box22839_8_gram80.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram80_run (by decide +kernel)

def box22839_8_gram76 : Tree 12 := .split 1 0x5310 4 5 (183061442184699) box22839_8_gram77 box22839_8_gram80
private theorem box22839_8_gram76_checked : box22839_8_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram76_run box22839_8_gram76_left_eq box22839_8_gram76_right_eq box22839_8_gram77_checked box22839_8_gram80_checked

def box22839_8_gram74 : Tree 12 := .split 9 0xa154425391435042a5414375425343818451 0 5 (168979340323455) box22839_8_gram75 box22839_8_gram76
theorem box22839_8_gram74_checked : box22839_8_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram74_run box22839_8_gram74_left_eq box22839_8_gram74_right_eq box22839_8_gram75_checked box22839_8_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
