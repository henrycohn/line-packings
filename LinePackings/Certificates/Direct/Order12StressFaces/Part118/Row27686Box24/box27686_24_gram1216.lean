module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1215_left.bind (run row27686Orientation.signs 6 0x983080737081807387a175a1))).map Grid.toRows)
private def box27686_24_gram1216_run0 : Option (Grid 12) := box27686_24_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1216_run0_eq : (box27686_24_gram1215_left.bind (run row27686Orientation.signs 6 0x983080737081807387a175a1)) = box27686_24_gram1216_run0 := by decide +kernel

private theorem box27686_24_gram1216_run : box27686_24_gram1215_left.bind (run row27686Orientation.signs 6 0x983080737081807387a175a1) = box27686_24_gram1216_run0 :=
  box27686_24_gram1216_run0_eq

private def box27686_24_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1216_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram1216_left : Option (Grid 12) := box27686_24_gram1216_leftRows.map Grid.ofRows
private theorem box27686_24_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1216_run0 0 0 3 7 (102012884035909) false = box27686_24_gram1216_left := by decide +kernel

private def box27686_24_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1216_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram1216_right : Option (Grid 12) := box27686_24_gram1216_rightRows.map Grid.ofRows
private theorem box27686_24_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1216_run0 0 0 3 7 (102012884035909) true = box27686_24_gram1216_right := by decide +kernel

private def box27686_24_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1216_left.bind (run row27686Orientation.signs 17 0x6372918376536372983091803270b3a89287b7839783827381738073a37170313270))).map Grid.toRows)
private def box27686_24_gram1217_run0 : Option (Grid 12) := box27686_24_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1217_run0_eq : (box27686_24_gram1216_left.bind (run row27686Orientation.signs 17 0x6372918376536372983091803270b3a89287b7839783827381738073a37170313270)) = box27686_24_gram1217_run0 := by decide +kernel

private theorem box27686_24_gram1217_run : box27686_24_gram1216_left.bind (run row27686Orientation.signs 17 0x6372918376536372983091803270b3a89287b7839783827381738073a37170313270) = box27686_24_gram1217_run0 :=
  box27686_24_gram1217_run0_eq

private def box27686_24_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1217_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1217_left : Option (Grid 12) := box27686_24_gram1217_leftRows.map Grid.ofRows
private theorem box27686_24_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1217_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1217_left := by decide +kernel

private def box27686_24_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1217_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1217_right : Option (Grid 12) := box27686_24_gram1217_rightRows.map Grid.ofRows
private theorem box27686_24_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1217_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1217_right := by decide +kernel

private def box27686_24_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1217_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1879198719741917497839183817387a198719741))).map Grid.toRows)
private def box27686_24_gram1218_run0 : Option (Grid 12) := box27686_24_gram1218_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1218_run0_eq : (box27686_24_gram1217_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1879198719741917497839183817387a198719741)) = box27686_24_gram1218_run0 := by decide +kernel

private theorem box27686_24_gram1218_run : box27686_24_gram1217_left.bind (run row27686Orientation.signs 15 0x917497839183817387a1879198719741917497839183817387a198719741) = box27686_24_gram1218_run0 :=
  box27686_24_gram1218_run0_eq

def box27686_24_gram1218 : Tree 12 := .close 15 0x917497839183817387a1879198719741917497839183817387a198719741
private theorem box27686_24_gram1218_checked : box27686_24_gram1218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1217_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1218_run (by decide +kernel)

private def box27686_24_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1217_right.bind (run row27686Orientation.signs 17 0x849076539831903163709183b083817380737653607287a175a184a1537175417031))).map Grid.toRows)
private def box27686_24_gram1219_run0 : Option (Grid 12) := box27686_24_gram1219_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1219_run0_eq : (box27686_24_gram1217_right.bind (run row27686Orientation.signs 17 0x849076539831903163709183b083817380737653607287a175a184a1537175417031)) = box27686_24_gram1219_run0 := by decide +kernel

private theorem box27686_24_gram1219_run : box27686_24_gram1217_right.bind (run row27686Orientation.signs 17 0x849076539831903163709183b083817380737653607287a175a184a1537175417031) = box27686_24_gram1219_run0 :=
  box27686_24_gram1219_run0_eq

private def box27686_24_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1219_run0 0 0 1 10 (37951765890127) false).map Grid.toRows)
private def box27686_24_gram1219_left : Option (Grid 12) := box27686_24_gram1219_leftRows.map Grid.ofRows
private theorem box27686_24_gram1219_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1219_run0 0 0 1 10 (37951765890127) false = box27686_24_gram1219_left := by decide +kernel

private def box27686_24_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1219_run0 0 0 1 10 (37951765890127) true).map Grid.toRows)
private def box27686_24_gram1219_right : Option (Grid 12) := box27686_24_gram1219_rightRows.map Grid.ofRows
private theorem box27686_24_gram1219_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1219_run0 0 0 1 10 (37951765890127) true = box27686_24_gram1219_right := by decide +kernel

private def box27686_24_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1219_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285857382735273b25387a18541849032709840b398b58685735273817387a184a182a1708140815371a451854175419831903184908640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370))).map Grid.toRows)
private def box27686_24_gram1220_run0 : Option (Grid 12) := box27686_24_gram1220_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1220_run0_eq : (box27686_24_gram1219_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b285857382735273b25387a18541849032709840b398b58685735273817387a184a182a1708140815371a451854175419831903184908640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370)) = box27686_24_gram1220_run0 := by decide +kernel

private def box27686_24_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1220_run0.bind (run row27686Orientation.signs 16 0x31203287218782b6b285857382735273b25387a18541849032709840b398b586))).map Grid.toRows)
private def box27686_24_gram1220_run32 : Option (Grid 12) := box27686_24_gram1220_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1220_run32_eq : (box27686_24_gram1220_run0.bind (run row27686Orientation.signs 16 0x31203287218782b6b285857382735273b25387a18541849032709840b398b586)) = box27686_24_gram1220_run32 := by decide +kernel

private theorem box27686_24_gram1220_run : box27686_24_gram1219_left.bind (run row27686Orientation.signs 48 0x31203287218782b6b285857382735273b25387a18541849032709840b398b58685735273817387a184a182a1708140815371a451854175419831903184908640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370) = box27686_24_gram1220_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x31203287218782b6b285857382735273b25387a18541849032709840b398b58685735273817387a184a182a1708140815371a451854175419831903184908640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370 box27686_24_gram1220_run0_eq (box27686_24_gram1220_run32_eq)

def box27686_24_gram1220 : Tree 12 := .close 48 0x31203287218782b6b285857382735273b25387a18541849032709840b398b58685735273817387a184a182a1708140815371a451854175419831903184908640608764a5918381738073a653765387a175a184a154a153a1a471a371a4516370
private theorem box27686_24_gram1220_checked : box27686_24_gram1220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1219_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1220_run (by decide +kernel)

private def box27686_24_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1219_right.bind (run row27686Orientation.signs 32 0xb06296b863a8b5868640b78184904081a67198319031608764a5817361738073a653765387a185a184a184906370608791837653857154715371983161758173807387a175a1a471a3716370))).map Grid.toRows)
private def box27686_24_gram1221_run0 : Option (Grid 12) := box27686_24_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1221_run0_eq : (box27686_24_gram1219_right.bind (run row27686Orientation.signs 32 0xb06296b863a8b5868640b78184904081a67198319031608764a5817361738073a653765387a185a184a184906370608791837653857154715371983161758173807387a175a1a471a3716370)) = box27686_24_gram1221_run0 := by decide +kernel

private def box27686_24_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1221_run0.bind (run row27686Orientation.signs 6 0xb06296b863a8b5868640b781))).map Grid.toRows)
private def box27686_24_gram1221_run32 : Option (Grid 12) := box27686_24_gram1221_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1221_run32_eq : (box27686_24_gram1221_run0.bind (run row27686Orientation.signs 6 0xb06296b863a8b5868640b781)) = box27686_24_gram1221_run32 := by decide +kernel

private theorem box27686_24_gram1221_run : box27686_24_gram1219_right.bind (run row27686Orientation.signs 38 0xb06296b863a8b5868640b78184904081a67198319031608764a5817361738073a653765387a185a184a184906370608791837653857154715371983161758173807387a175a1a471a3716370) = box27686_24_gram1221_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb06296b863a8b5868640b78184904081a67198319031608764a5817361738073a653765387a185a184a184906370608791837653857154715371983161758173807387a175a1a471a3716370 box27686_24_gram1221_run0_eq (box27686_24_gram1221_run32_eq)

private def box27686_24_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1221_run32 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1221_left : Option (Grid 12) := box27686_24_gram1221_leftRows.map Grid.ofRows
private theorem box27686_24_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1221_run32 0 0 3 7 (96102164705950) false = box27686_24_gram1221_left := by decide +kernel

private def box27686_24_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1221_run32 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1221_right : Option (Grid 12) := box27686_24_gram1221_rightRows.map Grid.ofRows
private theorem box27686_24_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1221_run32 0 0 3 7 (96102164705950) true = box27686_24_gram1221_right := by decide +kernel

private def box27686_24_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1221_left.bind (run row27686Orientation.signs 32 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a5827352738073a653b253763287a1a271983184906490637032708640b3a8b58664a5a974a98397838573527381732173a0738073a65360727632a371537170313270))).map Grid.toRows)
private def box27686_24_gram1222_run0 : Option (Grid 12) := box27686_24_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1222_run0_eq : (box27686_24_gram1221_left.bind (run row27686Orientation.signs 32 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a5827352738073a653b253763287a1a271983184906490637032708640b3a8b58664a5a974a98397838573527381732173a0738073a65360727632a371537170313270)) = box27686_24_gram1222_run0 := by decide +kernel

private def box27686_24_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1222_run0.bind (run row27686Orientation.signs 17 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a58273))).map Grid.toRows)
private def box27686_24_gram1222_run32 : Option (Grid 12) := box27686_24_gram1222_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1222_run32_eq : (box27686_24_gram1222_run0.bind (run row27686Orientation.signs 17 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a58273)) = box27686_24_gram1222_run32 := by decide +kernel

private theorem box27686_24_gram1222_run : box27686_24_gram1221_left.bind (run row27686Orientation.signs 49 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a5827352738073a653b253763287a1a271983184906490637032708640b3a8b58664a5a974a98397838573527381732173a0738073a65360727632a371537170313270) = box27686_24_gram1222_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a5827352738073a653b253763287a1a271983184906490637032708640b3a8b58664a5a974a98397838573527381732173a0738073a65360727632a371537170313270 box27686_24_gram1222_run0_eq (box27686_24_gram1222_run32_eq)

def box27686_24_gram1222 : Tree 12 := .close 49 0x32b992b8b398328798b682b6b286b28592a09640864096b8608782b6b58664a5827352738073a653b253763287a1a271983184906490637032708640b3a8b58664a5a974a98397838573527381732173a0738073a65360727632a371537170313270
private theorem box27686_24_gram1222_checked : box27686_24_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1221_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1222_run (by decide +kernel)

private def box27686_24_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1221_right.bind (run row27686Orientation.signs 32 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1b78140819831903184906490b180637032708640b3a863a8b098b1976087b58664a5b785978391838573527381738073a65360727632a3715371703163703270))).map Grid.toRows)
private def box27686_24_gram1223_run0 : Option (Grid 12) := box27686_24_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1223_run0_eq : (box27686_24_gram1221_right.bind (run row27686Orientation.signs 32 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1b78140819831903184906490b180637032708640b3a863a8b098b1976087b58664a5b785978391838573527381738073a65360727632a3715371703163703270)) = box27686_24_gram1223_run0 := by decide +kernel

private def box27686_24_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1223_run0.bind (run row27686Orientation.signs 29 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1))).map Grid.toRows)
private def box27686_24_gram1223_run32 : Option (Grid 12) := box27686_24_gram1223_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1223_run32_eq : (box27686_24_gram1223_run0.bind (run row27686Orientation.signs 29 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1)) = box27686_24_gram1223_run32 := by decide +kernel

private theorem box27686_24_gram1223_run : box27686_24_gram1221_right.bind (run row27686Orientation.signs 61 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1b78140819831903184906490b180637032708640b3a863a8b098b1976087b58664a5b785978391838573527381738073a65360727632a3715371703163703270) = box27686_24_gram1223_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1b78140819831903184906490b180637032708640b3a863a8b098b1976087b58664a5b785978391838573527381738073a65360727632a3715371703163703270 box27686_24_gram1223_run0_eq (box27686_24_gram1223_run32_eq)

def box27686_24_gram1223 : Tree 12 := .close 61 0xb09898b68073b06287a1b28198319031b18021809640864096b8b098b197608782b664a5978391838273817321738073a653b253b062763287a1b78140819831903184906490b180637032708640b3a863a8b098b1976087b58664a5b785978391838573527381738073a65360727632a3715371703163703270
private theorem box27686_24_gram1223_checked : box27686_24_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1223_run (by decide +kernel)

def box27686_24_gram1221 : Tree 12 := .split 38 0xb06296b863a8b5868640b78184904081a67198319031608764a5817361738073a653765387a185a184a184906370608791837653857154715371983161758173807387a175a1a471a3716370 3 7 (96102164705950) box27686_24_gram1222 box27686_24_gram1223
private theorem box27686_24_gram1221_checked : box27686_24_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1219_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1221_run box27686_24_gram1221_left_eq box27686_24_gram1221_right_eq box27686_24_gram1222_checked box27686_24_gram1223_checked

def box27686_24_gram1219 : Tree 12 := .split 17 0x849076539831903163709183b083817380737653607287a175a184a1537175417031 1 10 (37951765890127) box27686_24_gram1220 box27686_24_gram1221
private theorem box27686_24_gram1219_checked : box27686_24_gram1219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1217_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1219_run box27686_24_gram1219_left_eq box27686_24_gram1219_right_eq box27686_24_gram1220_checked box27686_24_gram1221_checked

def box27686_24_gram1217 : Tree 12 := .split 17 0x6372918376536372983091803270b3a89287b7839783827381738073a37170313270 1 7 (-37951765890128) box27686_24_gram1218 box27686_24_gram1219
private theorem box27686_24_gram1217_checked : box27686_24_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1216_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1217_run box27686_24_gram1217_left_eq box27686_24_gram1217_right_eq box27686_24_gram1218_checked box27686_24_gram1219_checked

private def box27686_24_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1216_right.bind (run row27686Orientation.signs 15 0xb193b183b398983190318031b7839183817387a198309173817380737031))).map Grid.toRows)
private def box27686_24_gram1224_run0 : Option (Grid 12) := box27686_24_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1224_run0_eq : (box27686_24_gram1216_right.bind (run row27686Orientation.signs 15 0xb193b183b398983190318031b7839183817387a198309173817380737031)) = box27686_24_gram1224_run0 := by decide +kernel

private theorem box27686_24_gram1224_run : box27686_24_gram1216_right.bind (run row27686Orientation.signs 15 0xb193b183b398983190318031b7839183817387a198309173817380737031) = box27686_24_gram1224_run0 :=
  box27686_24_gram1224_run0_eq

private def box27686_24_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1224_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1224_left : Option (Grid 12) := box27686_24_gram1224_leftRows.map Grid.ofRows
private theorem box27686_24_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1224_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1224_left := by decide +kernel

private def box27686_24_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1224_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1224_right : Option (Grid 12) := box27686_24_gram1224_rightRows.map Grid.ofRows
private theorem box27686_24_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1224_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1224_right := by decide +kernel

private def box27686_24_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1224_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_24_gram1225_run0 : Option (Grid 12) := box27686_24_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1225_run0_eq : (box27686_24_gram1224_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_24_gram1225_run0 := by decide +kernel

private theorem box27686_24_gram1225_run : box27686_24_gram1224_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_24_gram1225_run0 :=
  box27686_24_gram1225_run0_eq

def box27686_24_gram1225 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_24_gram1225_checked : box27686_24_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1224_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1225_run (by decide +kernel)

private def box27686_24_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1224_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1ba81b781a271b1a9b1972173ba81b781ba71a9713270b197a9839783b7817081a37197317031))).map Grid.toRows)
private def box27686_24_gram1226_run0 : Option (Grid 12) := box27686_24_gram1226_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1226_run0_eq : (box27686_24_gram1224_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1ba81b781a271b1a9b1972173ba81b781ba71a9713270b197a9839783b7817081a37197317031)) = box27686_24_gram1226_run0 := by decide +kernel

private theorem box27686_24_gram1226_run : box27686_24_gram1224_right.bind (run row27686Orientation.signs 24 0x98b0b0988073b072b2a1ba81b781a271b1a9b1972173ba81b781ba71a9713270b197a9839783b7817081a37197317031) = box27686_24_gram1226_run0 :=
  box27686_24_gram1226_run0_eq

def box27686_24_gram1226 : Tree 12 := .close 24 0x98b0b0988073b072b2a1ba81b781a271b1a9b1972173ba81b781ba71a9713270b197a9839783b7817081a37197317031
private theorem box27686_24_gram1226_checked : box27686_24_gram1226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1224_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1226_run (by decide +kernel)

def box27686_24_gram1224 : Tree 12 := .split 15 0xb193b183b398983190318031b7839183817387a198309173817380737031 1 7 (-37951765890128) box27686_24_gram1225 box27686_24_gram1226
private theorem box27686_24_gram1224_checked : box27686_24_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1216_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1224_run box27686_24_gram1224_left_eq box27686_24_gram1224_right_eq box27686_24_gram1225_checked box27686_24_gram1226_checked

def box27686_24_gram1216 : Tree 12 := .split 6 0x983080737081807387a175a1 3 7 (102012884035909) box27686_24_gram1217 box27686_24_gram1224
theorem box27686_24_gram1216_checked : box27686_24_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1215_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1216_run box27686_24_gram1216_left_eq box27686_24_gram1216_right_eq box27686_24_gram1217_checked box27686_24_gram1224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
