module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_8_gram53_run : box27136_8_gram29_right.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram29_right :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram29_right

private def box27136_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram29_right 0 0 3 7 (139403343787288) false).map Grid.toRows)
private def box27136_8_gram53_left : Option (Grid 12) := box27136_8_gram53_leftRows.map Grid.ofRows
private theorem box27136_8_gram53_left_eq : splitChild? row27136Orientation.signs box27136_8_gram29_right 0 0 3 7 (139403343787288) false = box27136_8_gram53_left := by decide +kernel

private def box27136_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram29_right 0 0 3 7 (139403343787288) true).map Grid.toRows)
private def box27136_8_gram53_right : Option (Grid 12) := box27136_8_gram53_rightRows.map Grid.ofRows
private theorem box27136_8_gram53_right_eq : splitChild? row27136Orientation.signs box27136_8_gram29_right 0 0 3 7 (139403343787288) true = box27136_8_gram53_right := by decide +kernel

private def box27136_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram53_left.bind (run row27136Orientation.signs 28 0x649792767692928121808273321021808273321032802180827381438043827132109174b9a3847371432180843071309374827380737043))).map Grid.toRows)
private def box27136_8_gram54_run0 : Option (Grid 12) := box27136_8_gram54_run0Rows.map Grid.ofRows
private theorem box27136_8_gram54_run0_eq : (box27136_8_gram53_left.bind (run row27136Orientation.signs 28 0x649792767692928121808273321021808273321032802180827381438043827132109174b9a3847371432180843071309374827380737043)) = box27136_8_gram54_run0 := by decide +kernel

private theorem box27136_8_gram54_run : box27136_8_gram53_left.bind (run row27136Orientation.signs 28 0x649792767692928121808273321021808273321032802180827381438043827132109174b9a3847371432180843071309374827380737043) = box27136_8_gram54_run0 :=
  box27136_8_gram54_run0_eq

private def box27136_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram54_run0 0 0 4 7 (-33564170990412) false).map Grid.toRows)
private def box27136_8_gram54_left : Option (Grid 12) := box27136_8_gram54_leftRows.map Grid.ofRows
private theorem box27136_8_gram54_left_eq : splitChild? row27136Orientation.signs box27136_8_gram54_run0 0 0 4 7 (-33564170990412) false = box27136_8_gram54_left := by decide +kernel

private def box27136_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram54_run0 0 0 4 7 (-33564170990412) true).map Grid.toRows)
private def box27136_8_gram54_right : Option (Grid 12) := box27136_8_gram54_rightRows.map Grid.ofRows
private theorem box27136_8_gram54_right_eq : splitChild? row27136Orientation.signs box27136_8_gram54_run0 0 0 4 7 (-33564170990412) true = box27136_8_gram54_right := by decide +kernel

private def box27136_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram54_left.bind (run row27136Orientation.signs 32 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276a1b56394a194a974937491746074b9a3ba5381438043769282919781928182717041218093baa9b8b398b19893a471a4a194a974a87491748473827371433210))).map Grid.toRows)
private def box27136_8_gram55_run0 : Option (Grid 12) := box27136_8_gram55_run0Rows.map Grid.ofRows
private theorem box27136_8_gram55_run0_eq : (box27136_8_gram54_left.bind (run row27136Orientation.signs 32 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276a1b56394a194a974937491746074b9a3ba5381438043769282919781928182717041218093baa9b8b398b19893a471a4a194a974a87491748473827371433210)) = box27136_8_gram55_run0 := by decide +kernel

private def box27136_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram55_run0.bind (run row27136Orientation.signs 32 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276))).map Grid.toRows)
private def box27136_8_gram55_run32 : Option (Grid 12) := box27136_8_gram55_run32Rows.map Grid.ofRows
private theorem box27136_8_gram55_run32_eq : (box27136_8_gram55_run0.bind (run row27136Orientation.signs 32 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276)) = box27136_8_gram55_run32 := by decide +kernel

private def box27136_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram55_run32.bind (run row27136Orientation.signs 23 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b398))).map Grid.toRows)
private def box27136_8_gram55_run64 : Option (Grid 12) := box27136_8_gram55_run64Rows.map Grid.ofRows
private theorem box27136_8_gram55_run64_eq : (box27136_8_gram55_run32.bind (run row27136Orientation.signs 23 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b398)) = box27136_8_gram55_run64 := by decide +kernel

private theorem box27136_8_gram55_run : box27136_8_gram54_left.bind (run row27136Orientation.signs 87 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276a1b56394a194a974937491746074b9a3ba5381438043769282919781928182717041218093baa9b8b398b19893a471a4a194a974a87491748473827371433210) = box27136_8_gram55_run64 :=
  run_from_eq row27136Orientation.signs 32 55 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276a1b56394a194a974937491746074b9a3ba5381438043769282919781928182717041218093baa9b8b398b19893a471a4a194a974a87491748473827371433210 box27136_8_gram55_run0_eq (run_from_eq row27136Orientation.signs 32 23 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276 box27136_8_gram55_run32_eq (box27136_8_gram55_run64_eq))

def box27136_8_gram55 : Tree 12 := .close 87 0x92bab2a9b2969276a974a274a9b3a2b3b9a3ba53764297819281827164702130321093ba42ba32baa3b960a9b39842a7a6976497b296927671a4a974937491749074a9b3a6b3a2b3b9a3ba5376926372906282919781928182714271a0412180321093baa9b8b498b398b2969276a1b56394a194a974937491746074b9a3ba5381438043769282919781928182717041218093baa9b8b398b19893a471a4a194a974a87491748473827371433210
private theorem box27136_8_gram55_checked : box27136_8_gram55.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram55_run (by decide +kernel)

private def box27136_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram54_right.bind (run row27136Orientation.signs 32 0x90629281827121809140714092768094709482749074978382738143804390627642829192814271423184903280218064709740934071403210649792768094709460748273906276428291928142714231328021806470423032106497927660748273814380437692703282919281827121806470327064979374917490746074847382737143704376923210))).map Grid.toRows)
private def box27136_8_gram56_run0 : Option (Grid 12) := box27136_8_gram56_run0Rows.map Grid.ofRows
private theorem box27136_8_gram56_run0_eq : (box27136_8_gram54_right.bind (run row27136Orientation.signs 32 0x90629281827121809140714092768094709482749074978382738143804390627642829192814271423184903280218064709740934071403210649792768094709460748273906276428291928142714231328021806470423032106497927660748273814380437692703282919281827121806470327064979374917490746074847382737143704376923210)) = box27136_8_gram56_run0 := by decide +kernel

private def box27136_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram56_run0.bind (run row27136Orientation.signs 32 0x906292818271218091407140927680947094827490749783827381438043906276428291928142714231849032802180647097409340714032106497927680947094607482739062764282919281))).map Grid.toRows)
private def box27136_8_gram56_run32 : Option (Grid 12) := box27136_8_gram56_run32Rows.map Grid.ofRows
private theorem box27136_8_gram56_run32_eq : (box27136_8_gram56_run0.bind (run row27136Orientation.signs 32 0x906292818271218091407140927680947094827490749783827381438043906276428291928142714231849032802180647097409340714032106497927680947094607482739062764282919281)) = box27136_8_gram56_run32 := by decide +kernel

private def box27136_8_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram56_run32.bind (run row27136Orientation.signs 7 0x9062928182712180914071409276))).map Grid.toRows)
private def box27136_8_gram56_run64 : Option (Grid 12) := box27136_8_gram56_run64Rows.map Grid.ofRows
private theorem box27136_8_gram56_run64_eq : (box27136_8_gram56_run32.bind (run row27136Orientation.signs 7 0x9062928182712180914071409276)) = box27136_8_gram56_run64 := by decide +kernel

private theorem box27136_8_gram56_run : box27136_8_gram54_right.bind (run row27136Orientation.signs 71 0x90629281827121809140714092768094709482749074978382738143804390627642829192814271423184903280218064709740934071403210649792768094709460748273906276428291928142714231328021806470423032106497927660748273814380437692703282919281827121806470327064979374917490746074847382737143704376923210) = box27136_8_gram56_run64 :=
  run_from_eq row27136Orientation.signs 32 39 0x90629281827121809140714092768094709482749074978382738143804390627642829192814271423184903280218064709740934071403210649792768094709460748273906276428291928142714231328021806470423032106497927660748273814380437692703282919281827121806470327064979374917490746074847382737143704376923210 box27136_8_gram56_run0_eq (run_from_eq row27136Orientation.signs 32 7 0x906292818271218091407140927680947094827490749783827381438043906276428291928142714231849032802180647097409340714032106497927680947094607482739062764282919281 box27136_8_gram56_run32_eq (box27136_8_gram56_run64_eq))

def box27136_8_gram56 : Tree 12 := .close 71 0x90629281827121809140714092768094709482749074978382738143804390627642829192814271423184903280218064709740934071403210649792768094709460748273906276428291928142714231328021806470423032106497927660748273814380437692703282919281827121806470327064979374917490746074847382737143704376923210
private theorem box27136_8_gram56_checked : box27136_8_gram56.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram56_run (by decide +kernel)

def box27136_8_gram54 : Tree 12 := .split 28 0x649792767692928121808273321021808273321032802180827381438043827132109174b9a3847371432180843071309374827380737043 4 7 (-33564170990412) box27136_8_gram55 box27136_8_gram56
private theorem box27136_8_gram54_checked : box27136_8_gram54.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram54_run box27136_8_gram54_left_eq box27136_8_gram54_right_eq box27136_8_gram55_checked box27136_8_gram56_checked

private def box27136_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram53_right.bind (run row27136Orientation.signs 2 0x80737043))).map Grid.toRows)
private def box27136_8_gram57_run0 : Option (Grid 12) := box27136_8_gram57_run0Rows.map Grid.ofRows
private theorem box27136_8_gram57_run0_eq : (box27136_8_gram53_right.bind (run row27136Orientation.signs 2 0x80737043)) = box27136_8_gram57_run0 := by decide +kernel

private theorem box27136_8_gram57_run : box27136_8_gram53_right.bind (run row27136Orientation.signs 2 0x80737043) = box27136_8_gram57_run0 :=
  box27136_8_gram57_run0_eq

private def box27136_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram57_run0 0 0 4 7 (-33564170990412) false).map Grid.toRows)
private def box27136_8_gram57_left : Option (Grid 12) := box27136_8_gram57_leftRows.map Grid.ofRows
private theorem box27136_8_gram57_left_eq : splitChild? row27136Orientation.signs box27136_8_gram57_run0 0 0 4 7 (-33564170990412) false = box27136_8_gram57_left := by decide +kernel

private def box27136_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram57_run0 0 0 4 7 (-33564170990412) true).map Grid.toRows)
private def box27136_8_gram57_right : Option (Grid 12) := box27136_8_gram57_rightRows.map Grid.ofRows
private theorem box27136_8_gram57_right_eq : splitChild? row27136Orientation.signs box27136_8_gram57_run0 0 0 4 7 (-33564170990412) true = box27136_8_gram57_right := by decide +kernel

private def box27136_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram57_left.bind (run row27136Orientation.signs 11 0x32102180b9a380436072714071309374847382737043))).map Grid.toRows)
private def box27136_8_gram58_run0 : Option (Grid 12) := box27136_8_gram58_run0Rows.map Grid.ofRows
private theorem box27136_8_gram58_run0_eq : (box27136_8_gram57_left.bind (run row27136Orientation.signs 11 0x32102180b9a380436072714071309374847382737043)) = box27136_8_gram58_run0 := by decide +kernel

private theorem box27136_8_gram58_run : box27136_8_gram57_left.bind (run row27136Orientation.signs 11 0x32102180b9a380436072714071309374847382737043) = box27136_8_gram58_run0 :=
  box27136_8_gram58_run0_eq

private def box27136_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram58_run0 0 0 3 7 (150688254206224) false).map Grid.toRows)
private def box27136_8_gram58_left : Option (Grid 12) := box27136_8_gram58_leftRows.map Grid.ofRows
private theorem box27136_8_gram58_left_eq : splitChild? row27136Orientation.signs box27136_8_gram58_run0 0 0 3 7 (150688254206224) false = box27136_8_gram58_left := by decide +kernel

private def box27136_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram58_run0 0 0 3 7 (150688254206224) true).map Grid.toRows)
private def box27136_8_gram58_right : Option (Grid 12) := box27136_8_gram58_rightRows.map Grid.ofRows
private theorem box27136_8_gram58_right_eq : splitChild? row27136Orientation.signs box27136_8_gram58_run0 0 0 3 7 (150688254206224) true = box27136_8_gram58_right := by decide +kernel

private def box27136_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram58_left.bind (run row27136Orientation.signs 32 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a07290628291978192818271218092766394a67491746074a2b38143804376928291978192818271218032106497b296927684738143804376928471927182712180917484738273807371437043))).map Grid.toRows)
private def box27136_8_gram59_run0 : Option (Grid 12) := box27136_8_gram59_run0Rows.map Grid.ofRows
private theorem box27136_8_gram59_run0_eq : (box27136_8_gram58_left.bind (run row27136Orientation.signs 32 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a07290628291978192818271218092766394a67491746074a2b38143804376928291978192818271218032106497b296927684738143804376928471927182712180917484738273807371437043)) = box27136_8_gram59_run0 := by decide +kernel

private def box27136_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram59_run0.bind (run row27136Orientation.signs 26 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a072906282919781928182712180))).map Grid.toRows)
private def box27136_8_gram59_run32 : Option (Grid 12) := box27136_8_gram59_run32Rows.map Grid.ofRows
private theorem box27136_8_gram59_run32_eq : (box27136_8_gram59_run0.bind (run row27136Orientation.signs 26 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a072906282919781928182712180)) = box27136_8_gram59_run32 := by decide +kernel

private theorem box27136_8_gram59_run : box27136_8_gram58_left.bind (run row27136Orientation.signs 58 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a07290628291978192818271218092766394a67491746074a2b38143804376928291978192818271218032106497b296927684738143804376928471927182712180917484738273807371437043) = box27136_8_gram59_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a07290628291978192818271218092766394a67491746074a2b38143804376928291978192818271218032106497b296927684738143804376928471927182712180917484738273807371437043 box27136_8_gram59_run0_eq (box27136_8_gram59_run32_eq)

def box27136_8_gram59 : Tree 12 := .close 58 0x80948073708290628291928182712130321060a9a69732879276a97491749074a6b376926372a07290628291978192818271218092766394a67491746074a2b38143804376928291978192818271218032106497b296927684738143804376928471927182712180917484738273807371437043
private theorem box27136_8_gram59_checked : box27136_8_gram59.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram59_run (by decide +kernel)

private def box27136_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram58_right.bind (run row27136Orientation.signs 32 0xa6b3a072637063946074a2b36497b29692763210b9a376926372927121809276a97450a3ba5380437692607297819281827121807140a37493749174a07484738273807371437043))).map Grid.toRows)
private def box27136_8_gram60_run0 : Option (Grid 12) := box27136_8_gram60_run0Rows.map Grid.ofRows
private theorem box27136_8_gram60_run0_eq : (box27136_8_gram58_right.bind (run row27136Orientation.signs 32 0xa6b3a072637063946074a2b36497b29692763210b9a376926372927121809276a97450a3ba5380437692607297819281827121807140a37493749174a07484738273807371437043)) = box27136_8_gram60_run0 := by decide +kernel

private def box27136_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram60_run0.bind (run row27136Orientation.signs 4 0xa6b3a07263706394))).map Grid.toRows)
private def box27136_8_gram60_run32 : Option (Grid 12) := box27136_8_gram60_run32Rows.map Grid.ofRows
private theorem box27136_8_gram60_run32_eq : (box27136_8_gram60_run0.bind (run row27136Orientation.signs 4 0xa6b3a07263706394)) = box27136_8_gram60_run32 := by decide +kernel

private theorem box27136_8_gram60_run : box27136_8_gram58_right.bind (run row27136Orientation.signs 36 0xa6b3a072637063946074a2b36497b29692763210b9a376926372927121809276a97450a3ba5380437692607297819281827121807140a37493749174a07484738273807371437043) = box27136_8_gram60_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0xa6b3a072637063946074a2b36497b29692763210b9a376926372927121809276a97450a3ba5380437692607297819281827121807140a37493749174a07484738273807371437043 box27136_8_gram60_run0_eq (box27136_8_gram60_run32_eq)

private def box27136_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram60_run32 0 0 4 7 (-39230739286572) false).map Grid.toRows)
private def box27136_8_gram60_left : Option (Grid 12) := box27136_8_gram60_leftRows.map Grid.ofRows
private theorem box27136_8_gram60_left_eq : splitChild? row27136Orientation.signs box27136_8_gram60_run32 0 0 4 7 (-39230739286572) false = box27136_8_gram60_left := by decide +kernel

private def box27136_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram60_run32 0 0 4 7 (-39230739286572) true).map Grid.toRows)
private def box27136_8_gram60_right : Option (Grid 12) := box27136_8_gram60_rightRows.map Grid.ofRows
private theorem box27136_8_gram60_right_eq : splitChild? row27136Orientation.signs box27136_8_gram60_run32 0 0 4 7 (-39230739286572) true = box27136_8_gram60_right := by decide +kernel

private def box27136_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram60_left.bind (run row27136Orientation.signs 32 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497b296a974a174a6b3a2b354a3ba5376926072906297819281827163703270714063a960a9a6979276a194a974a3749174a0747143704376929062978192717140))).map Grid.toRows)
private def box27136_8_gram61_run0 : Option (Grid 12) := box27136_8_gram61_run0Rows.map Grid.ofRows
private theorem box27136_8_gram61_run0_eq : (box27136_8_gram60_left.bind (run row27136Orientation.signs 32 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497b296a974a174a6b3a2b354a3ba5376926072906297819281827163703270714063a960a9a6979276a194a974a3749174a0747143704376929062978192717140)) = box27136_8_gram61_run0 := by decide +kernel

private def box27136_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram61_run0.bind (run row27136Orientation.signs 21 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497))).map Grid.toRows)
private def box27136_8_gram61_run32 : Option (Grid 12) := box27136_8_gram61_run32Rows.map Grid.ofRows
private theorem box27136_8_gram61_run32_eq : (box27136_8_gram61_run0.bind (run row27136Orientation.signs 21 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497)) = box27136_8_gram61_run32 := by decide +kernel

private theorem box27136_8_gram61_run : box27136_8_gram60_left.bind (run row27136Orientation.signs 53 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497b296a974a174a6b3a2b354a3ba5376926072906297819281827163703270714063a960a9a6979276a194a974a3749174a0747143704376929062978192717140) = box27136_8_gram61_run32 :=
  run_from_eq row27136Orientation.signs 32 21 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497b296a974a174a6b3a2b354a3ba5376926072906297819281827163703270714063a960a9a6979276a194a974a3749174a0747143704376929062978192717140 box27136_8_gram61_run0_eq (box27136_8_gram61_run32_eq)

def box27136_8_gram61 : Tree 12 := .close 53 0x506465b350a36472a0726072706254a15041649076406340632032ba76a964a963a960a942a7a6976497b296a974a174a6b3a2b354a3ba5376926072906297819281827163703270714063a960a9a6979276a194a974a3749174a0747143704376929062978192717140
private theorem box27136_8_gram61_checked : box27136_8_gram61.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram61_run (by decide +kernel)

private def box27136_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram60_right.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a3814380439062978192818271849076409340632032ba63a9a6976497b2969276a9746074b9a3ba5381437692906297819281847182719276a974a3749174a0746074814371437692978184717140))).map Grid.toRows)
private def box27136_8_gram62_run0 : Option (Grid 12) := box27136_8_gram62_run0Rows.map Grid.ofRows
private theorem box27136_8_gram62_run0_eq : (box27136_8_gram60_right.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a3814380439062978192818271849076409340632032ba63a9a6976497b2969276a9746074b9a3ba5381437692906297819281847182719276a974a3749174a0746074814371437692978184717140)) = box27136_8_gram62_run0 := by decide +kernel

private def box27136_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram62_run0.bind (run row27136Orientation.signs 29 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a38143804390629781928182718490))).map Grid.toRows)
private def box27136_8_gram62_run32 : Option (Grid 12) := box27136_8_gram62_run32Rows.map Grid.ofRows
private theorem box27136_8_gram62_run32_eq : (box27136_8_gram62_run0.bind (run row27136Orientation.signs 29 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a38143804390629781928182718490)) = box27136_8_gram62_run32 := by decide +kernel

private theorem box27136_8_gram62_run : box27136_8_gram60_right.bind (run row27136Orientation.signs 61 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a3814380439062978192818271849076409340632032ba63a9a6976497b2969276a9746074b9a3ba5381437692906297819281847182719276a974a3749174a0746074814371437692978184717140) = box27136_8_gram62_run32 :=
  run_from_eq row27136Orientation.signs 32 29 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a3814380439062978192818271849076409340632032ba63a9a6976497b2969276a9746074b9a3ba5381437692906297819281847182719276a974a3749174a0746074814371437692978184717140 box27136_8_gram62_run0_eq (box27136_8_gram62_run32_eq)

def box27136_8_gram62 : Tree 12 := .close 61 0x42979276427676a4a694a6b39781649042807640632032ba64a960a942a7a6976497b296a9749074a6b3b9a3814380439062978192818271849076409340632032ba63a9a6976497b2969276a9746074b9a3ba5381437692906297819281847182719276a974a3749174a0746074814371437692978184717140
private theorem box27136_8_gram62_checked : box27136_8_gram62.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram62_run (by decide +kernel)

def box27136_8_gram60 : Tree 12 := .split 36 0xa6b3a072637063946074a2b36497b29692763210b9a376926372927121809276a97450a3ba5380437692607297819281827121807140a37493749174a07484738273807371437043 4 7 (-39230739286572) box27136_8_gram61 box27136_8_gram62
private theorem box27136_8_gram60_checked : box27136_8_gram60.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram58_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram60_run box27136_8_gram60_left_eq box27136_8_gram60_right_eq box27136_8_gram61_checked box27136_8_gram62_checked

def box27136_8_gram58 : Tree 12 := .split 11 0x32102180b9a380436072714071309374847382737043 3 7 (150688254206224) box27136_8_gram59 box27136_8_gram60
private theorem box27136_8_gram58_checked : box27136_8_gram58.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram58_run box27136_8_gram58_left_eq box27136_8_gram58_right_eq box27136_8_gram59_checked box27136_8_gram60_checked

private def box27136_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram57_right.bind (run row27136Orientation.signs 3 0x321021808273))).map Grid.toRows)
private def box27136_8_gram63_run0 : Option (Grid 12) := box27136_8_gram63_run0Rows.map Grid.ofRows
private theorem box27136_8_gram63_run0_eq : (box27136_8_gram57_right.bind (run row27136Orientation.signs 3 0x321021808273)) = box27136_8_gram63_run0 := by decide +kernel

private theorem box27136_8_gram63_run : box27136_8_gram57_right.bind (run row27136Orientation.signs 3 0x321021808273) = box27136_8_gram63_run0 :=
  box27136_8_gram63_run0_eq

private def box27136_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram63_run0 0 0 3 7 (150688254206224) false).map Grid.toRows)
private def box27136_8_gram63_left : Option (Grid 12) := box27136_8_gram63_leftRows.map Grid.ofRows
private theorem box27136_8_gram63_left_eq : splitChild? row27136Orientation.signs box27136_8_gram63_run0 0 0 3 7 (150688254206224) false = box27136_8_gram63_left := by decide +kernel

private def box27136_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram63_run0 0 0 3 7 (150688254206224) true).map Grid.toRows)
private def box27136_8_gram63_right : Option (Grid 12) := box27136_8_gram63_rightRows.map Grid.ofRows
private theorem box27136_8_gram63_right_eq : splitChild? row27136Orientation.signs box27136_8_gram63_run0 0 0 3 7 (150688254206224) true = box27136_8_gram63_right := by decide +kernel

private def box27136_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram63_left.bind (run row27136Orientation.signs 32 0x9074708290628291978192818271213032103287927660748143804376926492829197819281827142312180423084738273814380433271843091748473807371437043))).map Grid.toRows)
private def box27136_8_gram64_run0 : Option (Grid 12) := box27136_8_gram64_run0Rows.map Grid.ofRows
private theorem box27136_8_gram64_run0_eq : (box27136_8_gram63_left.bind (run row27136Orientation.signs 32 0x9074708290628291978192818271213032103287927660748143804376926492829197819281827142312180423084738273814380433271843091748473807371437043)) = box27136_8_gram64_run0 := by decide +kernel

private def box27136_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram64_run0.bind (run row27136Orientation.signs 2 0x90747082))).map Grid.toRows)
private def box27136_8_gram64_run32 : Option (Grid 12) := box27136_8_gram64_run32Rows.map Grid.ofRows
private theorem box27136_8_gram64_run32_eq : (box27136_8_gram64_run0.bind (run row27136Orientation.signs 2 0x90747082)) = box27136_8_gram64_run32 := by decide +kernel

private theorem box27136_8_gram64_run : box27136_8_gram63_left.bind (run row27136Orientation.signs 34 0x9074708290628291978192818271213032103287927660748143804376926492829197819281827142312180423084738273814380433271843091748473807371437043) = box27136_8_gram64_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x9074708290628291978192818271213032103287927660748143804376926492829197819281827142312180423084738273814380433271843091748473807371437043 box27136_8_gram64_run0_eq (box27136_8_gram64_run32_eq)

def box27136_8_gram64 : Tree 12 := .close 34 0x9074708290628291978192818271213032103287927660748143804376926492829197819281827142312180423084738273814380433271843091748473807371437043
private theorem box27136_8_gram64_checked : box27136_8_gram64.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram64_run (by decide +kernel)

private def box27136_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram63_right.bind (run row27136Orientation.signs 32 0x8271218071408230813032878094709480439062829197819281827121303210328792769174607484738143769282919781928184718271218064979276917481438043769260729781928184718271218091748473827380737143704371407130))).map Grid.toRows)
private def box27136_8_gram65_run0 : Option (Grid 12) := box27136_8_gram65_run0Rows.map Grid.ofRows
private theorem box27136_8_gram65_run0_eq : (box27136_8_gram63_right.bind (run row27136Orientation.signs 32 0x8271218071408230813032878094709480439062829197819281827121303210328792769174607484738143769282919781928184718271218064979276917481438043769260729781928184718271218091748473827380737143704371407130)) = box27136_8_gram65_run0 := by decide +kernel

private def box27136_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram65_run0.bind (run row27136Orientation.signs 17 0x82712180714082308130328780947094804390628291978192818271213032103287))).map Grid.toRows)
private def box27136_8_gram65_run32 : Option (Grid 12) := box27136_8_gram65_run32Rows.map Grid.ofRows
private theorem box27136_8_gram65_run32_eq : (box27136_8_gram65_run0.bind (run row27136Orientation.signs 17 0x82712180714082308130328780947094804390628291978192818271213032103287)) = box27136_8_gram65_run32 := by decide +kernel

private theorem box27136_8_gram65_run : box27136_8_gram63_right.bind (run row27136Orientation.signs 49 0x8271218071408230813032878094709480439062829197819281827121303210328792769174607484738143769282919781928184718271218064979276917481438043769260729781928184718271218091748473827380737143704371407130) = box27136_8_gram65_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x8271218071408230813032878094709480439062829197819281827121303210328792769174607484738143769282919781928184718271218064979276917481438043769260729781928184718271218091748473827380737143704371407130 box27136_8_gram65_run0_eq (box27136_8_gram65_run32_eq)

def box27136_8_gram65 : Tree 12 := .close 49 0x8271218071408230813032878094709480439062829197819281827121303210328792769174607484738143769282919781928184718271218064979276917481438043769260729781928184718271218091748473827380737143704371407130
private theorem box27136_8_gram65_checked : box27136_8_gram65.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram65_run (by decide +kernel)

def box27136_8_gram63 : Tree 12 := .split 3 0x321021808273 3 7 (150688254206224) box27136_8_gram64 box27136_8_gram65
private theorem box27136_8_gram63_checked : box27136_8_gram63.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram63_run box27136_8_gram63_left_eq box27136_8_gram63_right_eq box27136_8_gram64_checked box27136_8_gram65_checked

def box27136_8_gram57 : Tree 12 := .split 2 0x80737043 4 7 (-33564170990412) box27136_8_gram58 box27136_8_gram63
private theorem box27136_8_gram57_checked : box27136_8_gram57.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram57_run box27136_8_gram57_left_eq box27136_8_gram57_right_eq box27136_8_gram58_checked box27136_8_gram63_checked

def box27136_8_gram53 : Tree 12 := .split 0 0x0 3 7 (139403343787288) box27136_8_gram54 box27136_8_gram57
theorem box27136_8_gram53_checked : box27136_8_gram53.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram53_run box27136_8_gram53_left_eq box27136_8_gram53_right_eq box27136_8_gram54_checked box27136_8_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
