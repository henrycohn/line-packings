module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10.Bounds

/-! # Gram checks for row 22839 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram42_left.bind (run row22839Orientation.signs 2 0x43759541))).map Grid.toRows)
private def box22839_10_gram43_run0 : Option (Grid 12) := box22839_10_gram43_run0Rows.map Grid.ofRows
private theorem box22839_10_gram43_run0_eq : (box22839_10_gram42_left.bind (run row22839Orientation.signs 2 0x43759541)) = box22839_10_gram43_run0 := by decide +kernel

private theorem box22839_10_gram43_run : box22839_10_gram42_left.bind (run row22839Orientation.signs 2 0x43759541) = box22839_10_gram43_run0 :=
  box22839_10_gram43_run0_eq

private def box22839_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram43_run0 0 0 0 5 (169443780206877) false).map Grid.toRows)
private def box22839_10_gram43_left : Option (Grid 12) := box22839_10_gram43_leftRows.map Grid.ofRows
private theorem box22839_10_gram43_left_eq : splitChild? row22839Orientation.signs box22839_10_gram43_run0 0 0 0 5 (169443780206877) false = box22839_10_gram43_left := by decide +kernel

private def box22839_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram43_run0 0 0 0 5 (169443780206877) true).map Grid.toRows)
private def box22839_10_gram43_right : Option (Grid 12) := box22839_10_gram43_rightRows.map Grid.ofRows
private theorem box22839_10_gram43_right_eq : splitChild? row22839Orientation.signs box22839_10_gram43_run0 0 0 0 5 (169443780206877) true = box22839_10_gram43_right := by decide +kernel

private def box22839_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram43_left.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a78485739853715380537532537173514351705150212150954085308430213053203210738584758573715380538532753253718271735143518231502121508530213053203210738571537532813253718271735182315021215085302130531032107385715353717351405150212150853021305310321073855021649021502130531032106052502165408530213032108051405121505310))).map Grid.toRows)
private def box22839_10_gram44_run0 : Option (Grid 12) := box22839_10_gram44_run0Rows.map Grid.ofRows
private theorem box22839_10_gram44_run0_eq : (box22839_10_gram43_left.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a78485739853715380537532537173514351705150212150954085308430213053203210738584758573715380538532753253718271735143518231502121508530213053203210738571537532813253718271735182315021215085302130531032107385715353717351405150212150853021305310321073855021649021502130531032106052502165408530213032108051405121505310)) = box22839_10_gram44_run0 := by decide +kernel

private def box22839_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram44_run0.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a784857398537153805375325371735143517051502121509540853084302130532032107385847585737153805385327532537182717351435182315021215085302130532032107385715375328132537182717351823150212150))).map Grid.toRows)
private def box22839_10_gram44_run32 : Option (Grid 12) := box22839_10_gram44_run32Rows.map Grid.ofRows
private theorem box22839_10_gram44_run32_eq : (box22839_10_gram44_run0.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a784857398537153805375325371735143517051502121509540853084302130532032107385847585737153805385327532537182717351435182315021215085302130532032107385715375328132537182717351823150212150)) = box22839_10_gram44_run32 := by decide +kernel

private def box22839_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram44_run32.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a7848573985371538053753253717351435170515021215095408530))).map Grid.toRows)
private def box22839_10_gram44_run64 : Option (Grid 12) := box22839_10_gram44_run64Rows.map Grid.ofRows
private theorem box22839_10_gram44_run64_eq : (box22839_10_gram44_run32.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a7848573985371538053753253717351435170515021215095408530)) = box22839_10_gram44_run64 := by decide +kernel

private theorem box22839_10_gram44_run : box22839_10_gram43_left.bind (run row22839Orientation.signs 96 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a78485739853715380537532537173514351705150212150954085308430213053203210738584758573715380538532753253718271735143518231502121508530213053203210738571537532813253718271735182315021215085302130531032107385715353717351405150212150853021305310321073855021649021502130531032106052502165408530213032108051405121505310) = box22839_10_gram44_run64 :=
  run_from_eq row22839Orientation.signs 32 64 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a78485739853715380537532537173514351705150212150954085308430213053203210738584758573715380538532753253718271735143518231502121508530213053203210738571537532813253718271735182315021215085302130531032107385715353717351405150212150853021305310321073855021649021502130531032106052502165408530213032108051405121505310 box22839_10_gram44_run0_eq (run_from_eq row22839Orientation.signs 32 32 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a784857398537153805375325371735143517051502121509540853084302130532032107385847585737153805385327532537182717351435182315021215085302130532032107385715375328132537182717351823150212150 box22839_10_gram44_run32_eq (box22839_10_gram44_run64_eq))

def box22839_10_gram44 : Tree 12 := .close 96 0x54a8a5b6a6b584758573753253717351a64065408530843053203210a098a587a0877385a78485739853715380537532537173514351705150212150954085308430213053203210738584758573715380538532753253718271735143518231502121508530213053203210738571537532813253718271735182315021215085302130531032107385715353717351405150212150853021305310321073855021649021502130531032106052502165408530213032108051405121505310
private theorem box22839_10_gram44_checked : box22839_10_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram44_run (by decide +kernel)

private def box22839_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram43_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_10_gram45_run0 : Option (Grid 12) := box22839_10_gram45_run0Rows.map Grid.ofRows
private theorem box22839_10_gram45_run0_eq : (box22839_10_gram43_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_10_gram45_run0 := by decide +kernel

private theorem box22839_10_gram45_run : box22839_10_gram43_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_10_gram45_run0 :=
  box22839_10_gram45_run0_eq

private def box22839_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram45_run0 0 0 4 5 (138791021602545) false).map Grid.toRows)
private def box22839_10_gram45_left : Option (Grid 12) := box22839_10_gram45_leftRows.map Grid.ofRows
private theorem box22839_10_gram45_left_eq : splitChild? row22839Orientation.signs box22839_10_gram45_run0 0 0 4 5 (138791021602545) false = box22839_10_gram45_left := by decide +kernel

private def box22839_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram45_run0 0 0 4 5 (138791021602545) true).map Grid.toRows)
private def box22839_10_gram45_right : Option (Grid 12) := box22839_10_gram45_rightRows.map Grid.ofRows
private theorem box22839_10_gram45_right_eq : splitChild? row22839Orientation.signs box22839_10_gram45_run0 0 0 4 5 (138791021602545) true = box22839_10_gram45_right := by decide +kernel

private theorem box22839_10_gram46_run : box22839_10_gram45_left.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram45_left :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram45_left

private def box22839_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram45_left 0 0 0 5 (188647729160825) false).map Grid.toRows)
private def box22839_10_gram46_left : Option (Grid 12) := box22839_10_gram46_leftRows.map Grid.ofRows
private theorem box22839_10_gram46_left_eq : splitChild? row22839Orientation.signs box22839_10_gram45_left 0 0 0 5 (188647729160825) false = box22839_10_gram46_left := by decide +kernel

private def box22839_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram45_left 0 0 0 5 (188647729160825) true).map Grid.toRows)
private def box22839_10_gram46_right : Option (Grid 12) := box22839_10_gram46_rightRows.map Grid.ofRows
private theorem box22839_10_gram46_right_eq : splitChild? row22839Orientation.signs box22839_10_gram45_left 0 0 0 5 (188647729160825) true = box22839_10_gram46_right := by decide +kernel

private def box22839_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram46_left.bind (run row22839Orientation.signs 6 0x649060524051853165405310))).map Grid.toRows)
private def box22839_10_gram47_run0 : Option (Grid 12) := box22839_10_gram47_run0Rows.map Grid.ofRows
private theorem box22839_10_gram47_run0_eq : (box22839_10_gram46_left.bind (run row22839Orientation.signs 6 0x649060524051853165405310)) = box22839_10_gram47_run0 := by decide +kernel

private theorem box22839_10_gram47_run : box22839_10_gram46_left.bind (run row22839Orientation.signs 6 0x649060524051853165405310) = box22839_10_gram47_run0 :=
  box22839_10_gram47_run0_eq

private def box22839_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram47_run0 0 0 4 5 (127926217656301) false).map Grid.toRows)
private def box22839_10_gram47_left : Option (Grid 12) := box22839_10_gram47_leftRows.map Grid.ofRows
private theorem box22839_10_gram47_left_eq : splitChild? row22839Orientation.signs box22839_10_gram47_run0 0 0 4 5 (127926217656301) false = box22839_10_gram47_left := by decide +kernel

private def box22839_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram47_run0 0 0 4 5 (127926217656301) true).map Grid.toRows)
private def box22839_10_gram47_right : Option (Grid 12) := box22839_10_gram47_rightRows.map Grid.ofRows
private theorem box22839_10_gram47_right_eq : splitChild? row22839Orientation.signs box22839_10_gram47_run0 0 0 4 5 (127926217656301) true = box22839_10_gram47_right := by decide +kernel

private def box22839_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram47_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab4a8b8a4b854b46084bab895b054b960b460b054b460b0549853b062b46095408475b26540516540))).map Grid.toRows)
private def box22839_10_gram48_run0 : Option (Grid 12) := box22839_10_gram48_run0Rows.map Grid.ofRows
private theorem box22839_10_gram48_run0_eq : (box22839_10_gram47_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab4a8b8a4b854b46084bab895b054b960b460b054b460b0549853b062b46095408475b26540516540)) = box22839_10_gram48_run0 := by decide +kernel

private theorem box22839_10_gram48_run : box22839_10_gram47_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab4a8b8a4b854b46084bab895b054b960b460b054b460b0549853b062b46095408475b26540516540) = box22839_10_gram48_run0 :=
  box22839_10_gram48_run0_eq

def box22839_10_gram48 : Tree 12 := .close 27 0x8574854184bab8a4b854854184bab4a8b8a4b854b46084bab895b054b960b460b054b460b0549853b062b46095408475b26540516540
private theorem box22839_10_gram48_checked : box22839_10_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram48_run (by decide +kernel)

private def box22839_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram47_right.bind (run row22839Orientation.signs 5 0xb154b460b051b9a6b154))).map Grid.toRows)
private def box22839_10_gram49_run0 : Option (Grid 12) := box22839_10_gram49_run0Rows.map Grid.ofRows
private theorem box22839_10_gram49_run0_eq : (box22839_10_gram47_right.bind (run row22839Orientation.signs 5 0xb154b460b051b9a6b154)) = box22839_10_gram49_run0 := by decide +kernel

private theorem box22839_10_gram49_run : box22839_10_gram47_right.bind (run row22839Orientation.signs 5 0xb154b460b051b9a6b154) = box22839_10_gram49_run0 :=
  box22839_10_gram49_run0_eq

private def box22839_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram49_run0 0 0 0 5 (179045754683851) false).map Grid.toRows)
private def box22839_10_gram49_left : Option (Grid 12) := box22839_10_gram49_leftRows.map Grid.ofRows
private theorem box22839_10_gram49_left_eq : splitChild? row22839Orientation.signs box22839_10_gram49_run0 0 0 0 5 (179045754683851) false = box22839_10_gram49_left := by decide +kernel

private def box22839_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram49_run0 0 0 0 5 (179045754683851) true).map Grid.toRows)
private def box22839_10_gram49_right : Option (Grid 12) := box22839_10_gram49_rightRows.map Grid.ofRows
private theorem box22839_10_gram49_right_eq : splitChild? row22839Orientation.signs box22839_10_gram49_run0 0 0 0 5 (179045754683851) true = box22839_10_gram49_right := by decide +kernel

private def box22839_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram49_left.bind (run row22839Orientation.signs 19 0x8754854184bab895b8a4b960b460954084308475b054985360524351b0514051853195405310))).map Grid.toRows)
private def box22839_10_gram50_run0 : Option (Grid 12) := box22839_10_gram50_run0Rows.map Grid.ofRows
private theorem box22839_10_gram50_run0_eq : (box22839_10_gram49_left.bind (run row22839Orientation.signs 19 0x8754854184bab895b8a4b960b460954084308475b054985360524351b0514051853195405310)) = box22839_10_gram50_run0 := by decide +kernel

private theorem box22839_10_gram50_run : box22839_10_gram49_left.bind (run row22839Orientation.signs 19 0x8754854184bab895b8a4b960b460954084308475b054985360524351b0514051853195405310) = box22839_10_gram50_run0 :=
  box22839_10_gram50_run0_eq

def box22839_10_gram50 : Tree 12 := .close 19 0x8754854184bab895b8a4b960b460954084308475b054985360524351b0514051853195405310
private theorem box22839_10_gram50_checked : box22839_10_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram50_run (by decide +kernel)

private def box22839_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram49_right.bind (run row22839Orientation.signs 29 0x8574854184bab895b8a4b960b4608430b0549853b052b460b2958475b265b043954065409240b354425375327351435140518531425032505310))).map Grid.toRows)
private def box22839_10_gram51_run0 : Option (Grid 12) := box22839_10_gram51_run0Rows.map Grid.ofRows
private theorem box22839_10_gram51_run0_eq : (box22839_10_gram49_right.bind (run row22839Orientation.signs 29 0x8574854184bab895b8a4b960b4608430b0549853b052b460b2958475b265b043954065409240b354425375327351435140518531425032505310)) = box22839_10_gram51_run0 := by decide +kernel

private theorem box22839_10_gram51_run : box22839_10_gram49_right.bind (run row22839Orientation.signs 29 0x8574854184bab895b8a4b960b4608430b0549853b052b460b2958475b265b043954065409240b354425375327351435140518531425032505310) = box22839_10_gram51_run0 :=
  box22839_10_gram51_run0_eq

def box22839_10_gram51 : Tree 12 := .close 29 0x8574854184bab895b8a4b960b4608430b0549853b052b460b2958475b265b043954065409240b354425375327351435140518531425032505310
private theorem box22839_10_gram51_checked : box22839_10_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram51_run (by decide +kernel)

def box22839_10_gram49 : Tree 12 := .split 5 0xb154b460b051b9a6b154 0 5 (179045754683851) box22839_10_gram50 box22839_10_gram51
private theorem box22839_10_gram49_checked : box22839_10_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram49_run box22839_10_gram49_left_eq box22839_10_gram49_right_eq box22839_10_gram50_checked box22839_10_gram51_checked

def box22839_10_gram47 : Tree 12 := .split 6 0x649060524051853165405310 4 5 (127926217656301) box22839_10_gram48 box22839_10_gram49
private theorem box22839_10_gram47_checked : box22839_10_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram47_run box22839_10_gram47_left_eq box22839_10_gram47_right_eq box22839_10_gram48_checked box22839_10_gram49_checked

private def box22839_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram46_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_10_gram52_run0 : Option (Grid 12) := box22839_10_gram52_run0Rows.map Grid.ofRows
private theorem box22839_10_gram52_run0_eq : (box22839_10_gram46_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_10_gram52_run0 := by decide +kernel

private theorem box22839_10_gram52_run : box22839_10_gram46_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_10_gram52_run0 :=
  box22839_10_gram52_run0_eq

private def box22839_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram52_run0 0 0 4 5 (127926217656301) false).map Grid.toRows)
private def box22839_10_gram52_left : Option (Grid 12) := box22839_10_gram52_leftRows.map Grid.ofRows
private theorem box22839_10_gram52_left_eq : splitChild? row22839Orientation.signs box22839_10_gram52_run0 0 0 4 5 (127926217656301) false = box22839_10_gram52_left := by decide +kernel

private def box22839_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram52_run0 0 0 4 5 (127926217656301) true).map Grid.toRows)
private def box22839_10_gram52_right : Option (Grid 12) := box22839_10_gram52_rightRows.map Grid.ofRows
private theorem box22839_10_gram52_right_eq : splitChild? row22839Orientation.signs box22839_10_gram52_run0 0 0 4 5 (127926217656301) true = box22839_10_gram52_right := by decide +kernel

private theorem box22839_10_gram53_run : box22839_10_gram52_left.bind (run row22839Orientation.signs 0 0x0) = box22839_10_gram52_left :=
  run_from_zero row22839Orientation.signs 0 box22839_10_gram52_left

private def box22839_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram52_left 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram53_left : Option (Grid 12) := box22839_10_gram53_leftRows.map Grid.ofRows
private theorem box22839_10_gram53_left_eq : splitChild? row22839Orientation.signs box22839_10_gram52_left 0 0 0 5 (198249703637799) false = box22839_10_gram53_left := by decide +kernel

private def box22839_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram52_left 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram53_right : Option (Grid 12) := box22839_10_gram53_rightRows.map Grid.ofRows
private theorem box22839_10_gram53_right_eq : splitChild? row22839Orientation.signs box22839_10_gram52_left 0 0 0 5 (198249703637799) true = box22839_10_gram53_right := by decide +kernel

private def box22839_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram53_left.bind (run row22839Orientation.signs 11 0xb043b354b460b043b354605243514051853165405310))).map Grid.toRows)
private def box22839_10_gram54_run0 : Option (Grid 12) := box22839_10_gram54_run0Rows.map Grid.ofRows
private theorem box22839_10_gram54_run0_eq : (box22839_10_gram53_left.bind (run row22839Orientation.signs 11 0xb043b354b460b043b354605243514051853165405310)) = box22839_10_gram54_run0 := by decide +kernel

private theorem box22839_10_gram54_run : box22839_10_gram53_left.bind (run row22839Orientation.signs 11 0xb043b354b460b043b354605243514051853165405310) = box22839_10_gram54_run0 :=
  box22839_10_gram54_run0_eq

private def box22839_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram54_run0 0 0 4 5 (122493815683179) false).map Grid.toRows)
private def box22839_10_gram54_left : Option (Grid 12) := box22839_10_gram54_leftRows.map Grid.ofRows
private theorem box22839_10_gram54_left_eq : splitChild? row22839Orientation.signs box22839_10_gram54_run0 0 0 4 5 (122493815683179) false = box22839_10_gram54_left := by decide +kernel

private def box22839_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram54_run0 0 0 4 5 (122493815683179) true).map Grid.toRows)
private def box22839_10_gram54_right : Option (Grid 12) := box22839_10_gram54_rightRows.map Grid.ofRows
private theorem box22839_10_gram54_right_eq : splitChild? row22839Orientation.signs box22839_10_gram54_run0 0 0 4 5 (122493815683179) true = box22839_10_gram54_right := by decide +kernel

private def box22839_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram54_left.bind (run row22839Orientation.signs 1 0xb354))).map Grid.toRows)
private def box22839_10_gram55_run0 : Option (Grid 12) := box22839_10_gram55_run0Rows.map Grid.ofRows
private theorem box22839_10_gram55_run0_eq : (box22839_10_gram54_left.bind (run row22839Orientation.signs 1 0xb354)) = box22839_10_gram55_run0 := by decide +kernel

private theorem box22839_10_gram55_run : box22839_10_gram54_left.bind (run row22839Orientation.signs 1 0xb354) = box22839_10_gram55_run0 :=
  box22839_10_gram55_run0_eq

private def box22839_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram55_run0 0 0 0 5 (193448716399312) false).map Grid.toRows)
private def box22839_10_gram55_left : Option (Grid 12) := box22839_10_gram55_leftRows.map Grid.ofRows
private theorem box22839_10_gram55_left_eq : splitChild? row22839Orientation.signs box22839_10_gram55_run0 0 0 0 5 (193448716399312) false = box22839_10_gram55_left := by decide +kernel

private def box22839_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram55_run0 0 0 0 5 (193448716399312) true).map Grid.toRows)
private def box22839_10_gram55_right : Option (Grid 12) := box22839_10_gram55_rightRows.map Grid.ofRows
private theorem box22839_10_gram55_right_eq : splitChild? row22839Orientation.signs box22839_10_gram55_run0 0 0 0 5 (193448716399312) true = box22839_10_gram55_right := by decide +kernel

private def box22839_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram55_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b46042509540b9a6b0549853b043904360528532803282714351405185313250215095405310))).map Grid.toRows)
private def box22839_10_gram56_run0 : Option (Grid 12) := box22839_10_gram56_run0Rows.map Grid.ofRows
private theorem box22839_10_gram56_run0_eq : (box22839_10_gram55_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b46042509540b9a6b0549853b043904360528532803282714351405185313250215095405310)) = box22839_10_gram56_run0 := by decide +kernel

private theorem box22839_10_gram56_run : box22839_10_gram55_left.bind (run row22839Orientation.signs 25 0x80438042824084bab895b960b46042509540b9a6b0549853b043904360528532803282714351405185313250215095405310) = box22839_10_gram56_run0 :=
  box22839_10_gram56_run0_eq

def box22839_10_gram56 : Tree 12 := .close 25 0x80438042824084bab895b960b46042509540b9a6b0549853b043904360528532803282714351405185313250215095405310
private theorem box22839_10_gram56_checked : box22839_10_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram56_run (by decide +kernel)

private def box22839_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram55_right.bind (run row22839Orientation.signs 25 0x804380428432824084bab89585328271b960b4604250b9a67154b05498539543b043435140518531b4603250215095405310))).map Grid.toRows)
private def box22839_10_gram57_run0 : Option (Grid 12) := box22839_10_gram57_run0Rows.map Grid.ofRows
private theorem box22839_10_gram57_run0_eq : (box22839_10_gram55_right.bind (run row22839Orientation.signs 25 0x804380428432824084bab89585328271b960b4604250b9a67154b05498539543b043435140518531b4603250215095405310)) = box22839_10_gram57_run0 := by decide +kernel

private theorem box22839_10_gram57_run : box22839_10_gram55_right.bind (run row22839Orientation.signs 25 0x804380428432824084bab89585328271b960b4604250b9a67154b05498539543b043435140518531b4603250215095405310) = box22839_10_gram57_run0 :=
  box22839_10_gram57_run0_eq

def box22839_10_gram57 : Tree 12 := .close 25 0x804380428432824084bab89585328271b960b4604250b9a67154b05498539543b043435140518531b4603250215095405310
private theorem box22839_10_gram57_checked : box22839_10_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram57_run (by decide +kernel)

def box22839_10_gram55 : Tree 12 := .split 1 0xb354 0 5 (193448716399312) box22839_10_gram56 box22839_10_gram57
private theorem box22839_10_gram55_checked : box22839_10_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram55_run box22839_10_gram55_left_eq box22839_10_gram55_right_eq box22839_10_gram56_checked box22839_10_gram57_checked

private def box22839_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram54_right.bind (run row22839Orientation.signs 27 0xb4858475b8a48574b85485438541b46084bab895b054b960b460b9a6b0549853b0436490b46095408475b354b043904343514051b460))).map Grid.toRows)
private def box22839_10_gram58_run0 : Option (Grid 12) := box22839_10_gram58_run0Rows.map Grid.ofRows
private theorem box22839_10_gram58_run0_eq : (box22839_10_gram54_right.bind (run row22839Orientation.signs 27 0xb4858475b8a48574b85485438541b46084bab895b054b960b460b9a6b0549853b0436490b46095408475b354b043904343514051b460)) = box22839_10_gram58_run0 := by decide +kernel

private theorem box22839_10_gram58_run : box22839_10_gram54_right.bind (run row22839Orientation.signs 27 0xb4858475b8a48574b85485438541b46084bab895b054b960b460b9a6b0549853b0436490b46095408475b354b043904343514051b460) = box22839_10_gram58_run0 :=
  box22839_10_gram58_run0_eq

def box22839_10_gram58 : Tree 12 := .close 27 0xb4858475b8a48574b85485438541b46084bab895b054b960b460b9a6b0549853b0436490b46095408475b354b043904343514051b460
private theorem box22839_10_gram58_checked : box22839_10_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram58_run (by decide +kernel)

def box22839_10_gram54 : Tree 12 := .split 11 0xb043b354b460b043b354605243514051853165405310 4 5 (122493815683179) box22839_10_gram55 box22839_10_gram58
private theorem box22839_10_gram54_checked : box22839_10_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram54_run box22839_10_gram54_left_eq box22839_10_gram54_right_eq box22839_10_gram55_checked box22839_10_gram58_checked

private def box22839_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram53_right.bind (run row22839Orientation.signs 3 0xb9a632505310))).map Grid.toRows)
private def box22839_10_gram59_run0 : Option (Grid 12) := box22839_10_gram59_run0Rows.map Grid.ofRows
private theorem box22839_10_gram59_run0_eq : (box22839_10_gram53_right.bind (run row22839Orientation.signs 3 0xb9a632505310)) = box22839_10_gram59_run0 := by decide +kernel

private theorem box22839_10_gram59_run : box22839_10_gram53_right.bind (run row22839Orientation.signs 3 0xb9a632505310) = box22839_10_gram59_run0 :=
  box22839_10_gram59_run0_eq

private def box22839_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram59_run0 0 0 4 5 (122493815683179) false).map Grid.toRows)
private def box22839_10_gram59_left : Option (Grid 12) := box22839_10_gram59_leftRows.map Grid.ofRows
private theorem box22839_10_gram59_left_eq : splitChild? row22839Orientation.signs box22839_10_gram59_run0 0 0 4 5 (122493815683179) false = box22839_10_gram59_left := by decide +kernel

private def box22839_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram59_run0 0 0 4 5 (122493815683179) true).map Grid.toRows)
private def box22839_10_gram59_right : Option (Grid 12) := box22839_10_gram59_rightRows.map Grid.ofRows
private theorem box22839_10_gram59_right_eq : splitChild? row22839Orientation.signs box22839_10_gram59_run0 0 0 4 5 (122493815683179) true = box22839_10_gram59_right := by decide +kernel

private def box22839_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram59_left.bind (run row22839Orientation.signs 30 0x80438042824084bab8958475857482538541b960b46084bab895b054b960b460b095b054b043b495b35482719540b495985342539543904343514051))).map Grid.toRows)
private def box22839_10_gram60_run0 : Option (Grid 12) := box22839_10_gram60_run0Rows.map Grid.ofRows
private theorem box22839_10_gram60_run0_eq : (box22839_10_gram59_left.bind (run row22839Orientation.signs 30 0x80438042824084bab8958475857482538541b960b46084bab895b054b960b460b095b054b043b495b35482719540b495985342539543904343514051)) = box22839_10_gram60_run0 := by decide +kernel

private theorem box22839_10_gram60_run : box22839_10_gram59_left.bind (run row22839Orientation.signs 30 0x80438042824084bab8958475857482538541b960b46084bab895b054b960b460b095b054b043b495b35482719540b495985342539543904343514051) = box22839_10_gram60_run0 :=
  box22839_10_gram60_run0_eq

def box22839_10_gram60 : Tree 12 := .close 30 0x80438042824084bab8958475857482538541b960b46084bab895b054b960b460b095b054b043b495b35482719540b495985342539543904343514051
private theorem box22839_10_gram60_checked : box22839_10_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram60_run (by decide +kernel)

private def box22839_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram59_right.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b854845385438541b46084bab895b09584758571b960b460b0957154b0549853b04395416490b495b354954391439043435140519540))).map Grid.toRows)
private def box22839_10_gram61_run0 : Option (Grid 12) := box22839_10_gram61_run0Rows.map Grid.ofRows
private theorem box22839_10_gram61_run0_eq : (box22839_10_gram59_right.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b854845385438541b46084bab895b09584758571b960b460b0957154b0549853b04395416490b495b354954391439043435140519540)) = box22839_10_gram61_run0 := by decide +kernel

private theorem box22839_10_gram61_run : box22839_10_gram59_right.bind (run row22839Orientation.signs 31 0xb4858475b8a48574b854845385438541b46084bab895b09584758571b960b460b0957154b0549853b04395416490b495b354954391439043435140519540) = box22839_10_gram61_run0 :=
  box22839_10_gram61_run0_eq

def box22839_10_gram61 : Tree 12 := .close 31 0xb4858475b8a48574b854845385438541b46084bab895b09584758571b960b460b0957154b0549853b04395416490b495b354954391439043435140519540
private theorem box22839_10_gram61_checked : box22839_10_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram61_run (by decide +kernel)

def box22839_10_gram59 : Tree 12 := .split 3 0xb9a632505310 4 5 (122493815683179) box22839_10_gram60 box22839_10_gram61
private theorem box22839_10_gram59_checked : box22839_10_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram59_run box22839_10_gram59_left_eq box22839_10_gram59_right_eq box22839_10_gram60_checked box22839_10_gram61_checked

def box22839_10_gram53 : Tree 12 := .split 0 0x0 0 5 (198249703637799) box22839_10_gram54 box22839_10_gram59
private theorem box22839_10_gram53_checked : box22839_10_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram53_run box22839_10_gram53_left_eq box22839_10_gram53_right_eq box22839_10_gram54_checked box22839_10_gram59_checked

private def box22839_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram52_right.bind (run row22839Orientation.signs 3 0x954191434351))).map Grid.toRows)
private def box22839_10_gram62_run0 : Option (Grid 12) := box22839_10_gram62_run0Rows.map Grid.ofRows
private theorem box22839_10_gram62_run0_eq : (box22839_10_gram52_right.bind (run row22839Orientation.signs 3 0x954191434351)) = box22839_10_gram62_run0 := by decide +kernel

private theorem box22839_10_gram62_run : box22839_10_gram52_right.bind (run row22839Orientation.signs 3 0x954191434351) = box22839_10_gram62_run0 :=
  box22839_10_gram62_run0_eq

private def box22839_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram62_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram62_left : Option (Grid 12) := box22839_10_gram62_leftRows.map Grid.ofRows
private theorem box22839_10_gram62_left_eq : splitChild? row22839Orientation.signs box22839_10_gram62_run0 0 0 0 5 (198249703637799) false = box22839_10_gram62_left := by decide +kernel

private def box22839_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram62_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram62_right : Option (Grid 12) := box22839_10_gram62_rightRows.map Grid.ofRows
private theorem box22839_10_gram62_right_eq : splitChild? row22839Orientation.signs box22839_10_gram62_run0 0 0 0 5 (198249703637799) true = box22839_10_gram62_right := by decide +kernel

private def box22839_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram62_left.bind (run row22839Orientation.signs 19 0xb354b460b9a6b052b29592404253954164903210914390436052435140518531215065405310))).map Grid.toRows)
private def box22839_10_gram63_run0 : Option (Grid 12) := box22839_10_gram63_run0Rows.map Grid.ofRows
private theorem box22839_10_gram63_run0_eq : (box22839_10_gram62_left.bind (run row22839Orientation.signs 19 0xb354b460b9a6b052b29592404253954164903210914390436052435140518531215065405310)) = box22839_10_gram63_run0 := by decide +kernel

private theorem box22839_10_gram63_run : box22839_10_gram62_left.bind (run row22839Orientation.signs 19 0xb354b460b9a6b052b29592404253954164903210914390436052435140518531215065405310) = box22839_10_gram63_run0 :=
  box22839_10_gram63_run0_eq

private def box22839_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram63_run0 0 0 4 5 (133358619629423) false).map Grid.toRows)
private def box22839_10_gram63_left : Option (Grid 12) := box22839_10_gram63_leftRows.map Grid.ofRows
private theorem box22839_10_gram63_left_eq : splitChild? row22839Orientation.signs box22839_10_gram63_run0 0 0 4 5 (133358619629423) false = box22839_10_gram63_left := by decide +kernel

private def box22839_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram63_run0 0 0 4 5 (133358619629423) true).map Grid.toRows)
private def box22839_10_gram63_right : Option (Grid 12) := box22839_10_gram63_rightRows.map Grid.ofRows
private theorem box22839_10_gram63_right_eq : splitChild? row22839Orientation.signs box22839_10_gram63_run0 0 0 4 5 (133358619629423) true = box22839_10_gram63_right := by decide +kernel

private def box22839_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram63_left.bind (run row22839Orientation.signs 14 0x85748543854184bab89598539541b960b4608475b054914343514051))).map Grid.toRows)
private def box22839_10_gram64_run0 : Option (Grid 12) := box22839_10_gram64_run0Rows.map Grid.ofRows
private theorem box22839_10_gram64_run0_eq : (box22839_10_gram63_left.bind (run row22839Orientation.signs 14 0x85748543854184bab89598539541b960b4608475b054914343514051)) = box22839_10_gram64_run0 := by decide +kernel

private theorem box22839_10_gram64_run : box22839_10_gram63_left.bind (run row22839Orientation.signs 14 0x85748543854184bab89598539541b960b4608475b054914343514051) = box22839_10_gram64_run0 :=
  box22839_10_gram64_run0_eq

def box22839_10_gram64 : Tree 12 := .close 14 0x85748543854184bab89598539541b960b4608475b054914343514051
private theorem box22839_10_gram64_checked : box22839_10_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram64_run (by decide +kernel)

private def box22839_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram63_right.bind (run row22839Orientation.signs 18 0x825385438243854184bab895985382719541b960b46095408475b054b043904343514051))).map Grid.toRows)
private def box22839_10_gram65_run0 : Option (Grid 12) := box22839_10_gram65_run0Rows.map Grid.ofRows
private theorem box22839_10_gram65_run0_eq : (box22839_10_gram63_right.bind (run row22839Orientation.signs 18 0x825385438243854184bab895985382719541b960b46095408475b054b043904343514051)) = box22839_10_gram65_run0 := by decide +kernel

private theorem box22839_10_gram65_run : box22839_10_gram63_right.bind (run row22839Orientation.signs 18 0x825385438243854184bab895985382719541b960b46095408475b054b043904343514051) = box22839_10_gram65_run0 :=
  box22839_10_gram65_run0_eq

def box22839_10_gram65 : Tree 12 := .close 18 0x825385438243854184bab895985382719541b960b46095408475b054b043904343514051
private theorem box22839_10_gram65_checked : box22839_10_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram65_run (by decide +kernel)

def box22839_10_gram63 : Tree 12 := .split 19 0xb354b460b9a6b052b29592404253954164903210914390436052435140518531215065405310 4 5 (133358619629423) box22839_10_gram64 box22839_10_gram65
private theorem box22839_10_gram63_checked : box22839_10_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram63_run box22839_10_gram63_left_eq box22839_10_gram63_right_eq box22839_10_gram64_checked box22839_10_gram65_checked

private def box22839_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram62_right.bind (run row22839Orientation.signs 10 0xb9a69785b3546490b49595439043435121505310))).map Grid.toRows)
private def box22839_10_gram66_run0 : Option (Grid 12) := box22839_10_gram66_run0Rows.map Grid.ofRows
private theorem box22839_10_gram66_run0_eq : (box22839_10_gram62_right.bind (run row22839Orientation.signs 10 0xb9a69785b3546490b49595439043435121505310)) = box22839_10_gram66_run0 := by decide +kernel

private theorem box22839_10_gram66_run : box22839_10_gram62_right.bind (run row22839Orientation.signs 10 0xb9a69785b3546490b49595439043435121505310) = box22839_10_gram66_run0 :=
  box22839_10_gram66_run0_eq

private def box22839_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram66_run0 0 0 4 5 (133358619629423) false).map Grid.toRows)
private def box22839_10_gram66_left : Option (Grid 12) := box22839_10_gram66_leftRows.map Grid.ofRows
private theorem box22839_10_gram66_left_eq : splitChild? row22839Orientation.signs box22839_10_gram66_run0 0 0 4 5 (133358619629423) false = box22839_10_gram66_left := by decide +kernel

private def box22839_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram66_run0 0 0 4 5 (133358619629423) true).map Grid.toRows)
private def box22839_10_gram66_right : Option (Grid 12) := box22839_10_gram66_rightRows.map Grid.ofRows
private theorem box22839_10_gram66_right_eq : splitChild? row22839Orientation.signs box22839_10_gram66_run0 0 0 4 5 (133358619629423) true = box22839_10_gram66_right := by decide +kernel

private def box22839_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram66_left.bind (run row22839Orientation.signs 26 0x82538543824382718541324084bab89584759853425321538571b960b4603240b09571949754b05442539543b043435140519541))).map Grid.toRows)
private def box22839_10_gram67_run0 : Option (Grid 12) := box22839_10_gram67_run0Rows.map Grid.ofRows
private theorem box22839_10_gram67_run0_eq : (box22839_10_gram66_left.bind (run row22839Orientation.signs 26 0x82538543824382718541324084bab89584759853425321538571b960b4603240b09571949754b05442539543b043435140519541)) = box22839_10_gram67_run0 := by decide +kernel

private theorem box22839_10_gram67_run : box22839_10_gram66_left.bind (run row22839Orientation.signs 26 0x82538543824382718541324084bab89584759853425321538571b960b4603240b09571949754b05442539543b043435140519541) = box22839_10_gram67_run0 :=
  box22839_10_gram67_run0_eq

def box22839_10_gram67 : Tree 12 := .close 26 0x82538543824382718541324084bab89584759853425321538571b960b4603240b09571949754b05442539543b043435140519541
private theorem box22839_10_gram67_checked : box22839_10_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram67_run (by decide +kernel)

private def box22839_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram66_right.bind (run row22839Orientation.signs 24 0x804380428432824084bab89580939853425385718271b960b4603240b09571949754b05442539543b043904343514051))).map Grid.toRows)
private def box22839_10_gram68_run0 : Option (Grid 12) := box22839_10_gram68_run0Rows.map Grid.ofRows
private theorem box22839_10_gram68_run0_eq : (box22839_10_gram66_right.bind (run row22839Orientation.signs 24 0x804380428432824084bab89580939853425385718271b960b4603240b09571949754b05442539543b043904343514051)) = box22839_10_gram68_run0 := by decide +kernel

private theorem box22839_10_gram68_run : box22839_10_gram66_right.bind (run row22839Orientation.signs 24 0x804380428432824084bab89580939853425385718271b960b4603240b09571949754b05442539543b043904343514051) = box22839_10_gram68_run0 :=
  box22839_10_gram68_run0_eq

def box22839_10_gram68 : Tree 12 := .close 24 0x804380428432824084bab89580939853425385718271b960b4603240b09571949754b05442539543b043904343514051
private theorem box22839_10_gram68_checked : box22839_10_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram68_run (by decide +kernel)

def box22839_10_gram66 : Tree 12 := .split 10 0xb9a69785b3546490b49595439043435121505310 4 5 (133358619629423) box22839_10_gram67 box22839_10_gram68
private theorem box22839_10_gram66_checked : box22839_10_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram66_run box22839_10_gram66_left_eq box22839_10_gram66_right_eq box22839_10_gram67_checked box22839_10_gram68_checked

def box22839_10_gram62 : Tree 12 := .split 3 0x954191434351 0 5 (198249703637799) box22839_10_gram63 box22839_10_gram66
private theorem box22839_10_gram62_checked : box22839_10_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram62_run box22839_10_gram62_left_eq box22839_10_gram62_right_eq box22839_10_gram63_checked box22839_10_gram66_checked

def box22839_10_gram52 : Tree 12 := .split 1 0x5310 4 5 (127926217656301) box22839_10_gram53 box22839_10_gram62
private theorem box22839_10_gram52_checked : box22839_10_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram52_run box22839_10_gram52_left_eq box22839_10_gram52_right_eq box22839_10_gram53_checked box22839_10_gram62_checked

def box22839_10_gram46 : Tree 12 := .split 0 0x0 0 5 (188647729160825) box22839_10_gram47 box22839_10_gram52
private theorem box22839_10_gram46_checked : box22839_10_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram46_run box22839_10_gram46_left_eq box22839_10_gram46_right_eq box22839_10_gram47_checked box22839_10_gram52_checked

private def box22839_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram45_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_10_gram69_run0 : Option (Grid 12) := box22839_10_gram69_run0Rows.map Grid.ofRows
private theorem box22839_10_gram69_run0_eq : (box22839_10_gram45_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_10_gram69_run0 := by decide +kernel

private theorem box22839_10_gram69_run : box22839_10_gram45_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_10_gram69_run0 :=
  box22839_10_gram69_run0_eq

private def box22839_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram69_run0 0 0 0 5 (188647729160825) false).map Grid.toRows)
private def box22839_10_gram69_left : Option (Grid 12) := box22839_10_gram69_leftRows.map Grid.ofRows
private theorem box22839_10_gram69_left_eq : splitChild? row22839Orientation.signs box22839_10_gram69_run0 0 0 0 5 (188647729160825) false = box22839_10_gram69_left := by decide +kernel

private def box22839_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram69_run0 0 0 0 5 (188647729160825) true).map Grid.toRows)
private def box22839_10_gram69_right : Option (Grid 12) := box22839_10_gram69_rightRows.map Grid.ofRows
private theorem box22839_10_gram69_right_eq : splitChild? row22839Orientation.signs box22839_10_gram69_run0 0 0 0 5 (188647729160825) true = box22839_10_gram69_right := by decide +kernel

private def box22839_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram69_left.bind (run row22839Orientation.signs 14 0x64909240321042539143605273514351805140518531215065405310))).map Grid.toRows)
private def box22839_10_gram70_run0 : Option (Grid 12) := box22839_10_gram70_run0Rows.map Grid.ofRows
private theorem box22839_10_gram70_run0_eq : (box22839_10_gram69_left.bind (run row22839Orientation.signs 14 0x64909240321042539143605273514351805140518531215065405310)) = box22839_10_gram70_run0 := by decide +kernel

private theorem box22839_10_gram70_run : box22839_10_gram69_left.bind (run row22839Orientation.signs 14 0x64909240321042539143605273514351805140518531215065405310) = box22839_10_gram70_run0 :=
  box22839_10_gram70_run0_eq

private def box22839_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram70_run0 0 0 4 5 (149655825548789) false).map Grid.toRows)
private def box22839_10_gram70_left : Option (Grid 12) := box22839_10_gram70_leftRows.map Grid.ofRows
private theorem box22839_10_gram70_left_eq : splitChild? row22839Orientation.signs box22839_10_gram70_run0 0 0 4 5 (149655825548789) false = box22839_10_gram70_left := by decide +kernel

private def box22839_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram70_run0 0 0 4 5 (149655825548789) true).map Grid.toRows)
private def box22839_10_gram70_right : Option (Grid 12) := box22839_10_gram70_rightRows.map Grid.ofRows
private theorem box22839_10_gram70_right_eq : splitChild? row22839Orientation.signs box22839_10_gram70_run0 0 0 4 5 (149655825548789) true = box22839_10_gram70_right := by decide +kernel

private def box22839_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram70_left.bind (run row22839Orientation.signs 5 0xb154b051b460b9a6b154))).map Grid.toRows)
private def box22839_10_gram71_run0 : Option (Grid 12) := box22839_10_gram71_run0Rows.map Grid.ofRows
private theorem box22839_10_gram71_run0_eq : (box22839_10_gram70_left.bind (run row22839Orientation.signs 5 0xb154b051b460b9a6b154)) = box22839_10_gram71_run0 := by decide +kernel

private theorem box22839_10_gram71_run : box22839_10_gram70_left.bind (run row22839Orientation.signs 5 0xb154b051b460b9a6b154) = box22839_10_gram71_run0 :=
  box22839_10_gram71_run0_eq

private def box22839_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram71_run0 0 0 0 5 (179045754683851) false).map Grid.toRows)
private def box22839_10_gram71_left : Option (Grid 12) := box22839_10_gram71_leftRows.map Grid.ofRows
private theorem box22839_10_gram71_left_eq : splitChild? row22839Orientation.signs box22839_10_gram71_run0 0 0 0 5 (179045754683851) false = box22839_10_gram71_left := by decide +kernel

private def box22839_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram71_run0 0 0 0 5 (179045754683851) true).map Grid.toRows)
private def box22839_10_gram71_right : Option (Grid 12) := box22839_10_gram71_rightRows.map Grid.ofRows
private theorem box22839_10_gram71_right_eq : splitChild? row22839Orientation.signs box22839_10_gram71_run0 0 0 0 5 (179045754683851) true = box22839_10_gram71_right := by decide +kernel

private def box22839_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram71_left.bind (run row22839Orientation.signs 20 0x84bab895b8a498538532b960b4609540843032108475b05460528271b05140518531b46021505310))).map Grid.toRows)
private def box22839_10_gram72_run0 : Option (Grid 12) := box22839_10_gram72_run0Rows.map Grid.ofRows
private theorem box22839_10_gram72_run0_eq : (box22839_10_gram71_left.bind (run row22839Orientation.signs 20 0x84bab895b8a498538532b960b4609540843032108475b05460528271b05140518531b46021505310)) = box22839_10_gram72_run0 := by decide +kernel

private theorem box22839_10_gram72_run : box22839_10_gram71_left.bind (run row22839Orientation.signs 20 0x84bab895b8a498538532b960b4609540843032108475b05460528271b05140518531b46021505310) = box22839_10_gram72_run0 :=
  box22839_10_gram72_run0_eq

def box22839_10_gram72 : Tree 12 := .close 20 0x84bab895b8a498538532b960b4609540843032108475b05460528271b05140518531b46021505310
private theorem box22839_10_gram72_checked : box22839_10_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram72_run (by decide +kernel)

private def box22839_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram71_right.bind (run row22839Orientation.signs 32 0x80538543804380428541824084bab8958571b960b46084757194b0549853975382534253b052753295416490b4603210b2957385954391439043827173514351b05140518531215095405310))).map Grid.toRows)
private def box22839_10_gram73_run0 : Option (Grid 12) := box22839_10_gram73_run0Rows.map Grid.ofRows
private theorem box22839_10_gram73_run0_eq : (box22839_10_gram71_right.bind (run row22839Orientation.signs 32 0x80538543804380428541824084bab8958571b960b46084757194b0549853975382534253b052753295416490b4603210b2957385954391439043827173514351b05140518531215095405310)) = box22839_10_gram73_run0 := by decide +kernel

private def box22839_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram73_run0.bind (run row22839Orientation.signs 6 0x805385438043804285418240))).map Grid.toRows)
private def box22839_10_gram73_run32 : Option (Grid 12) := box22839_10_gram73_run32Rows.map Grid.ofRows
private theorem box22839_10_gram73_run32_eq : (box22839_10_gram73_run0.bind (run row22839Orientation.signs 6 0x805385438043804285418240)) = box22839_10_gram73_run32 := by decide +kernel

private theorem box22839_10_gram73_run : box22839_10_gram71_right.bind (run row22839Orientation.signs 38 0x80538543804380428541824084bab8958571b960b46084757194b0549853975382534253b052753295416490b4603210b2957385954391439043827173514351b05140518531215095405310) = box22839_10_gram73_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0x80538543804380428541824084bab8958571b960b46084757194b0549853975382534253b052753295416490b4603210b2957385954391439043827173514351b05140518531215095405310 box22839_10_gram73_run0_eq (box22839_10_gram73_run32_eq)

def box22839_10_gram73 : Tree 12 := .close 38 0x80538543804380428541824084bab8958571b960b46084757194b0549853975382534253b052753295416490b4603210b2957385954391439043827173514351b05140518531215095405310
private theorem box22839_10_gram73_checked : box22839_10_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram73_run (by decide +kernel)

def box22839_10_gram71 : Tree 12 := .split 5 0xb154b051b460b9a6b154 0 5 (179045754683851) box22839_10_gram72 box22839_10_gram73
private theorem box22839_10_gram71_checked : box22839_10_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram71_run box22839_10_gram71_left_eq box22839_10_gram71_right_eq box22839_10_gram72_checked box22839_10_gram73_checked

private def box22839_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram70_right.bind (run row22839Orientation.signs 32 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098b295978598757194a9749754b054a083b0527532a0519541b4609540654092403240a798a398a198b295978598759754a354a154425391434351405195419540))).map Grid.toRows)
private def box22839_10_gram74_run0 : Option (Grid 12) := box22839_10_gram74_run0Rows.map Grid.ofRows
private theorem box22839_10_gram74_run0_eq : (box22839_10_gram70_right.bind (run row22839Orientation.signs 32 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098b295978598757194a9749754b054a083b0527532a0519541b4609540654092403240a798a398a198b295978598759754a354a154425391434351405195419540)) = box22839_10_gram74_run0 := by decide +kernel

private def box22839_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram74_run0.bind (run row22839Orientation.signs 24 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098))).map Grid.toRows)
private def box22839_10_gram74_run32 : Option (Grid 12) := box22839_10_gram74_run32Rows.map Grid.ofRows
private theorem box22839_10_gram74_run32_eq : (box22839_10_gram74_run0.bind (run row22839Orientation.signs 24 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098)) = box22839_10_gram74_run32 := by decide +kernel

private theorem box22839_10_gram74_run : box22839_10_gram70_right.bind (run row22839Orientation.signs 56 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098b295978598757194a9749754b054a083b0527532a0519541b4609540654092403240a798a398a198b295978598759754a354a154425391434351405195419540) = box22839_10_gram74_run32 :=
  run_from_eq row22839Orientation.signs 32 24 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098b295978598757194a9749754b054a083b0527532a0519541b4609540654092403240a798a398a198b295978598759754a354a154425391434351405195419540 box22839_10_gram74_run0_eq (box22839_10_gram74_run32_eq)

def box22839_10_gram74 : Tree 12 := .close 56 0xb0a4b054b4a0b460b0a4b054a0546052b46065baa098a5b6a6b59875a974b0548053b0528571b460a640a540a598a098b295978598757194a9749754b054a083b0527532a0519541b4609540654092403240a798a398a198b295978598759754a354a154425391434351405195419540
private theorem box22839_10_gram74_checked : box22839_10_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram74_run (by decide +kernel)

def box22839_10_gram70 : Tree 12 := .split 14 0x64909240321042539143605273514351805140518531215065405310 4 5 (149655825548789) box22839_10_gram71 box22839_10_gram74
private theorem box22839_10_gram70_checked : box22839_10_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram70_run box22839_10_gram70_left_eq box22839_10_gram70_right_eq box22839_10_gram71_checked box22839_10_gram74_checked

private def box22839_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22839_10_gram75_run0 : Option (Grid 12) := box22839_10_gram75_run0Rows.map Grid.ofRows
private theorem box22839_10_gram75_run0_eq : (box22839_10_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310)) = box22839_10_gram75_run0 := by decide +kernel

private theorem box22839_10_gram75_run : box22839_10_gram69_right.bind (run row22839Orientation.signs 3 0x914343515310) = box22839_10_gram75_run0 :=
  box22839_10_gram75_run0_eq

private def box22839_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram75_run0 0 0 4 5 (149655825548789) false).map Grid.toRows)
private def box22839_10_gram75_left : Option (Grid 12) := box22839_10_gram75_leftRows.map Grid.ofRows
private theorem box22839_10_gram75_left_eq : splitChild? row22839Orientation.signs box22839_10_gram75_run0 0 0 4 5 (149655825548789) false = box22839_10_gram75_left := by decide +kernel

private def box22839_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram75_run0 0 0 4 5 (149655825548789) true).map Grid.toRows)
private def box22839_10_gram75_right : Option (Grid 12) := box22839_10_gram75_rightRows.map Grid.ofRows
private theorem box22839_10_gram75_right_eq : splitChild? row22839Orientation.signs box22839_10_gram75_run0 0 0 4 5 (149655825548789) true = box22839_10_gram75_right := by decide +kernel

private def box22839_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram75_left.bind (run row22839Orientation.signs 10 0x3240b9a665934253a6406340a0419754a1549541))).map Grid.toRows)
private def box22839_10_gram76_run0 : Option (Grid 12) := box22839_10_gram76_run0Rows.map Grid.ofRows
private theorem box22839_10_gram76_run0_eq : (box22839_10_gram75_left.bind (run row22839Orientation.signs 10 0x3240b9a665934253a6406340a0419754a1549541)) = box22839_10_gram76_run0 := by decide +kernel

private theorem box22839_10_gram76_run : box22839_10_gram75_left.bind (run row22839Orientation.signs 10 0x3240b9a665934253a6406340a0419754a1549541) = box22839_10_gram76_run0 :=
  box22839_10_gram76_run0_eq

private def box22839_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram76_run0 0 0 0 5 (198249703637799) false).map Grid.toRows)
private def box22839_10_gram76_left : Option (Grid 12) := box22839_10_gram76_leftRows.map Grid.ofRows
private theorem box22839_10_gram76_left_eq : splitChild? row22839Orientation.signs box22839_10_gram76_run0 0 0 0 5 (198249703637799) false = box22839_10_gram76_left := by decide +kernel

private def box22839_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_10_gram76_run0 0 0 0 5 (198249703637799) true).map Grid.toRows)
private def box22839_10_gram76_right : Option (Grid 12) := box22839_10_gram76_rightRows.map Grid.ofRows
private theorem box22839_10_gram76_right_eq : splitChild? row22839Orientation.signs box22839_10_gram76_run0 0 0 0 5 (198249703637799) true = box22839_10_gram76_right := by decide +kernel

private def box22839_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram76_left.bind (run row22839Orientation.signs 32 0x4283825385438243854184bab895985385718271b960b460b0957194b0544253b052954164903210b495b2959785847595439143904360524351405185319231325021505310))).map Grid.toRows)
private def box22839_10_gram77_run0 : Option (Grid 12) := box22839_10_gram77_run0Rows.map Grid.ofRows
private theorem box22839_10_gram77_run0_eq : (box22839_10_gram76_left.bind (run row22839Orientation.signs 32 0x4283825385438243854184bab895985385718271b960b460b0957194b0544253b052954164903210b495b2959785847595439143904360524351405185319231325021505310)) = box22839_10_gram77_run0 := by decide +kernel

private def box22839_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram77_run0.bind (run row22839Orientation.signs 3 0x428382538543))).map Grid.toRows)
private def box22839_10_gram77_run32 : Option (Grid 12) := box22839_10_gram77_run32Rows.map Grid.ofRows
private theorem box22839_10_gram77_run32_eq : (box22839_10_gram77_run0.bind (run row22839Orientation.signs 3 0x428382538543)) = box22839_10_gram77_run32 := by decide +kernel

private theorem box22839_10_gram77_run : box22839_10_gram76_left.bind (run row22839Orientation.signs 35 0x4283825385438243854184bab895985385718271b960b460b0957194b0544253b052954164903210b495b2959785847595439143904360524351405185319231325021505310) = box22839_10_gram77_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x4283825385438243854184bab895985385718271b960b460b0957194b0544253b052954164903210b495b2959785847595439143904360524351405185319231325021505310 box22839_10_gram77_run0_eq (box22839_10_gram77_run32_eq)

def box22839_10_gram77 : Tree 12 := .close 35 0x4283825385438243854184bab895985385718271b960b460b0957194b0544253b052954164903210b495b2959785847595439143904360524351405185319231325021505310
private theorem box22839_10_gram77_checked : box22839_10_gram77.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box22839_10_gram77_run (by decide +kernel)

private def box22839_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram76_right.bind (run row22839Orientation.signs 32 0x84324281824182403240843084bab895b960b460b095b054985342539543b05260428571827164904390b495b2957194975392534253954390434351405121505310))).map Grid.toRows)
private def box22839_10_gram78_run0 : Option (Grid 12) := box22839_10_gram78_run0Rows.map Grid.ofRows
private theorem box22839_10_gram78_run0_eq : (box22839_10_gram76_right.bind (run row22839Orientation.signs 32 0x84324281824182403240843084bab895b960b460b095b054985342539543b05260428571827164904390b495b2957194975392534253954390434351405121505310)) = box22839_10_gram78_run0 := by decide +kernel

private def box22839_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram78_run0.bind (run row22839Orientation.signs 1 0x8432))).map Grid.toRows)
private def box22839_10_gram78_run32 : Option (Grid 12) := box22839_10_gram78_run32Rows.map Grid.ofRows
private theorem box22839_10_gram78_run32_eq : (box22839_10_gram78_run0.bind (run row22839Orientation.signs 1 0x8432)) = box22839_10_gram78_run32 := by decide +kernel

private theorem box22839_10_gram78_run : box22839_10_gram76_right.bind (run row22839Orientation.signs 33 0x84324281824182403240843084bab895b960b460b095b054985342539543b05260428571827164904390b495b2957194975392534253954390434351405121505310) = box22839_10_gram78_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x84324281824182403240843084bab895b960b460b095b054985342539543b05260428571827164904390b495b2957194975392534253954390434351405121505310 box22839_10_gram78_run0_eq (box22839_10_gram78_run32_eq)

def box22839_10_gram78 : Tree 12 := .close 33 0x84324281824182403240843084bab895b960b460b095b054985342539543b05260428571827164904390b495b2957194975392534253954390434351405121505310
private theorem box22839_10_gram78_checked : box22839_10_gram78.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram78_run (by decide +kernel)

def box22839_10_gram76 : Tree 12 := .split 10 0x3240b9a665934253a6406340a0419754a1549541 0 5 (198249703637799) box22839_10_gram77 box22839_10_gram78
private theorem box22839_10_gram76_checked : box22839_10_gram76.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram75_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram76_run box22839_10_gram76_left_eq box22839_10_gram76_right_eq box22839_10_gram77_checked box22839_10_gram78_checked

private def box22839_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram75_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340a198a0989875a97497548093a083425391439043604275329541a041649043903240a798a3987395978598759754a354a1544253954391439043435140519541))).map Grid.toRows)
private def box22839_10_gram79_run0 : Option (Grid 12) := box22839_10_gram79_run0Rows.map Grid.ofRows
private theorem box22839_10_gram79_run0_eq : (box22839_10_gram75_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340a198a0989875a97497548093a083425391439043604275329541a041649043903240a798a3987395978598759754a354a1544253954391439043435140519541)) = box22839_10_gram79_run0 := by decide +kernel

private def box22839_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_10_gram79_run0.bind (run row22839Orientation.signs 23 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340))).map Grid.toRows)
private def box22839_10_gram79_run32 : Option (Grid 12) := box22839_10_gram79_run32Rows.map Grid.ofRows
private theorem box22839_10_gram79_run32_eq : (box22839_10_gram79_run0.bind (run row22839Orientation.signs 23 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340)) = box22839_10_gram79_run32 := by decide +kernel

private theorem box22839_10_gram79_run : box22839_10_gram75_right.bind (run row22839Orientation.signs 55 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340a198a0989875a97497548093a083425391439043604275329541a041649043903240a798a3987395978598759754a354a1544253954391439043435140519541) = box22839_10_gram79_run32 :=
  run_from_eq row22839Orientation.signs 32 23 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340a198a0989875a97497548093a083425391439043604275329541a041649043903240a798a3987395978598759754a354a1544253954391439043435140519541 box22839_10_gram79_run0_eq (box22839_10_gram79_run32_eq)

def box22839_10_gram79 : Tree 12 := .close 55 0xa5b6a6b565936352a541a640324065baa198a098a5b6a6b59875975465936042a5419541534164904390a6406340a198a0989875a97497548093a083425391439043604275329541a041649043903240a798a3987395978598759754a354a1544253954391439043435140519541
private theorem box22839_10_gram79_checked : box22839_10_gram79.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box22839_10_gram79_run (by decide +kernel)

def box22839_10_gram75 : Tree 12 := .split 3 0x914343515310 4 5 (149655825548789) box22839_10_gram76 box22839_10_gram79
private theorem box22839_10_gram75_checked : box22839_10_gram75.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram75_run box22839_10_gram75_left_eq box22839_10_gram75_right_eq box22839_10_gram76_checked box22839_10_gram79_checked

def box22839_10_gram69 : Tree 12 := .split 1 0x4051 0 5 (188647729160825) box22839_10_gram70 box22839_10_gram75
private theorem box22839_10_gram69_checked : box22839_10_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram69_run box22839_10_gram69_left_eq box22839_10_gram69_right_eq box22839_10_gram70_checked box22839_10_gram75_checked

def box22839_10_gram45 : Tree 12 := .split 2 0x64904051 4 5 (138791021602545) box22839_10_gram46 box22839_10_gram69
private theorem box22839_10_gram45_checked : box22839_10_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box22839_10_gram45_run box22839_10_gram45_left_eq box22839_10_gram45_right_eq box22839_10_gram46_checked box22839_10_gram69_checked

def box22839_10_gram43 : Tree 12 := .split 2 0x43759541 0 5 (169443780206877) box22839_10_gram44 box22839_10_gram45
theorem box22839_10_gram43_checked : box22839_10_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box22839_10_gram43_run box22839_10_gram43_left_eq box22839_10_gram43_right_eq box22839_10_gram44_checked box22839_10_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
