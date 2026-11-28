module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1297_left.bind (run row27686Orientation.signs 7 0x9830807370818173807387a175a1))).map Grid.toRows)
private def box27686_25_gram1298_run0 : Option (Grid 12) := box27686_25_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1298_run0_eq : (box27686_25_gram1297_left.bind (run row27686Orientation.signs 7 0x9830807370818173807387a175a1)) = box27686_25_gram1298_run0 := by decide +kernel

private theorem box27686_25_gram1298_run : box27686_25_gram1297_left.bind (run row27686Orientation.signs 7 0x9830807370818173807387a175a1) = box27686_25_gram1298_run0 :=
  box27686_25_gram1298_run0_eq

private def box27686_25_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1298_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram1298_left : Option (Grid 12) := box27686_25_gram1298_leftRows.map Grid.ofRows
private theorem box27686_25_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1298_run0 0 0 3 7 (102330846047587) false = box27686_25_gram1298_left := by decide +kernel

private def box27686_25_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1298_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram1298_right : Option (Grid 12) := box27686_25_gram1298_rightRows.map Grid.ofRows
private theorem box27686_25_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1298_run0 0 0 3 7 (102330846047587) true = box27686_25_gram1298_right := by decide +kernel

private def box27686_25_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1298_left.bind (run row27686Orientation.signs 20 0x9183b0838173637287a176536372918032709830b3a89287b7838473827381738073a37170313270))).map Grid.toRows)
private def box27686_25_gram1299_run0 : Option (Grid 12) := box27686_25_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1299_run0_eq : (box27686_25_gram1298_left.bind (run row27686Orientation.signs 20 0x9183b0838173637287a176536372918032709830b3a89287b7838473827381738073a37170313270)) = box27686_25_gram1299_run0 := by decide +kernel

private theorem box27686_25_gram1299_run : box27686_25_gram1298_left.bind (run row27686Orientation.signs 20 0x9183b0838173637287a176536372918032709830b3a89287b7838473827381738073a37170313270) = box27686_25_gram1299_run0 :=
  box27686_25_gram1299_run0_eq

private def box27686_25_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1299_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1299_left : Option (Grid 12) := box27686_25_gram1299_leftRows.map Grid.ofRows
private theorem box27686_25_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1299_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1299_left := by decide +kernel

private def box27686_25_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1299_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1299_right : Option (Grid 12) := box27686_25_gram1299_rightRows.map Grid.ofRows
private theorem box27686_25_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1299_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1299_right := by decide +kernel

private def box27686_25_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1299_left.bind (run row27686Orientation.signs 18 0x918491748493978387914391987184719741917497839183817387a184a19871a4719741))).map Grid.toRows)
private def box27686_25_gram1300_run0 : Option (Grid 12) := box27686_25_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1300_run0_eq : (box27686_25_gram1299_left.bind (run row27686Orientation.signs 18 0x918491748493978387914391987184719741917497839183817387a184a19871a4719741)) = box27686_25_gram1300_run0 := by decide +kernel

private theorem box27686_25_gram1300_run : box27686_25_gram1299_left.bind (run row27686Orientation.signs 18 0x918491748493978387914391987184719741917497839183817387a184a19871a4719741) = box27686_25_gram1300_run0 :=
  box27686_25_gram1300_run0_eq

def box27686_25_gram1300 : Tree 12 := .close 18 0x918491748493978387914391987184719741917497839183817387a184a19871a4719741
private theorem box27686_25_gram1300_checked : box27686_25_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1300_run (by decide +kernel)

private def box27686_25_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1299_right.bind (run row27686Orientation.signs 14 0x608721737653408184906370327080737653607287a175a184a17031))).map Grid.toRows)
private def box27686_25_gram1301_run0 : Option (Grid 12) := box27686_25_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1301_run0_eq : (box27686_25_gram1299_right.bind (run row27686Orientation.signs 14 0x608721737653408184906370327080737653607287a175a184a17031)) = box27686_25_gram1301_run0 := by decide +kernel

private theorem box27686_25_gram1301_run : box27686_25_gram1299_right.bind (run row27686Orientation.signs 14 0x608721737653408184906370327080737653607287a175a184a17031) = box27686_25_gram1301_run0 :=
  box27686_25_gram1301_run0_eq

private def box27686_25_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1301_run0 0 0 1 10 (38475957199675) false).map Grid.toRows)
private def box27686_25_gram1301_left : Option (Grid 12) := box27686_25_gram1301_leftRows.map Grid.ofRows
private theorem box27686_25_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1301_run0 0 0 1 10 (38475957199675) false = box27686_25_gram1301_left := by decide +kernel

private def box27686_25_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1301_run0 0 0 1 10 (38475957199675) true).map Grid.toRows)
private def box27686_25_gram1301_right : Option (Grid 12) := box27686_25_gram1301_rightRows.map Grid.ofRows
private theorem box27686_25_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1301_run0 0 0 1 10 (38475957199675) true = box27686_25_gram1301_right := by decide +kernel

private def box27686_25_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1301_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582735273b25385418490327098408640b398b586857387a184a182a1708140815371a4518541754198319031849098408640608764a59183527381738073a653765387a175a184a154a153a1a471a371a4516370))).map Grid.toRows)
private def box27686_25_gram1302_run0 : Option (Grid 12) := box27686_25_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1302_run0_eq : (box27686_25_gram1301_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b28582735273b25385418490327098408640b398b586857387a184a182a1708140815371a4518541754198319031849098408640608764a59183527381738073a653765387a175a184a154a153a1a471a371a4516370)) = box27686_25_gram1302_run0 := by decide +kernel

private def box27686_25_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1302_run0.bind (run row27686Orientation.signs 15 0x31203287218782b6b28582735273b25385418490327098408640b398b586))).map Grid.toRows)
private def box27686_25_gram1302_run32 : Option (Grid 12) := box27686_25_gram1302_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1302_run32_eq : (box27686_25_gram1302_run0.bind (run row27686Orientation.signs 15 0x31203287218782b6b28582735273b25385418490327098408640b398b586)) = box27686_25_gram1302_run32 := by decide +kernel

private theorem box27686_25_gram1302_run : box27686_25_gram1301_left.bind (run row27686Orientation.signs 47 0x31203287218782b6b28582735273b25385418490327098408640b398b586857387a184a182a1708140815371a4518541754198319031849098408640608764a59183527381738073a653765387a175a184a154a153a1a471a371a4516370) = box27686_25_gram1302_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x31203287218782b6b28582735273b25385418490327098408640b398b586857387a184a182a1708140815371a4518541754198319031849098408640608764a59183527381738073a653765387a175a184a154a153a1a471a371a4516370 box27686_25_gram1302_run0_eq (box27686_25_gram1302_run32_eq)

def box27686_25_gram1302 : Tree 12 := .close 47 0x31203287218782b6b28582735273b25385418490327098408640b398b586857387a184a182a1708140815371a4518541754198319031849098408640608764a59183527381738073a653765387a175a184a154a153a1a471a371a4516370
private theorem box27686_25_gram1302_checked : box27686_25_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1301_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1302_run (by decide +kernel)

private def box27686_25_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1301_right.bind (run row27686Orientation.signs 32 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640b098608764a59183817361738073a653765387a185a184a19831903184906370608791838173765387a14081857154715371617575a184a1a471a371a2716370))).map Grid.toRows)
private def box27686_25_gram1303_run0 : Option (Grid 12) := box27686_25_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1303_run0_eq : (box27686_25_gram1301_right.bind (run row27686Orientation.signs 32 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640b098608764a59183817361738073a653765387a185a184a19831903184906370608791838173765387a14081857154715371617575a184a1a471a371a2716370)) = box27686_25_gram1303_run0 := by decide +kernel

private def box27686_25_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1303_run0.bind (run row27686Orientation.signs 18 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640))).map Grid.toRows)
private def box27686_25_gram1303_run32 : Option (Grid 12) := box27686_25_gram1303_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1303_run32_eq : (box27686_25_gram1303_run0.bind (run row27686Orientation.signs 18 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640)) = box27686_25_gram1303_run32 := by decide +kernel

private theorem box27686_25_gram1303_run : box27686_25_gram1301_right.bind (run row27686Orientation.signs 50 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640b098608764a59183817361738073a653765387a185a184a19831903184906370608791838173765387a14081857154715371617575a184a1a471a371a2716370) = box27686_25_gram1303_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640b098608764a59183817361738073a653765387a185a184a19831903184906370608791838173765387a14081857154715371617575a184a1a471a371a2716370 box27686_25_gram1303_run0_eq (box27686_25_gram1303_run32_eq)

private def box27686_25_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1303_run32 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1303_left : Option (Grid 12) := box27686_25_gram1303_leftRows.map Grid.ofRows
private theorem box27686_25_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1303_run32 0 0 3 7 (96427529165306) false = box27686_25_gram1303_left := by decide +kernel

private def box27686_25_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1303_run32 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1303_right : Option (Grid 12) := box27686_25_gram1303_rightRows.map Grid.ofRows
private theorem box27686_25_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1303_run32 0 0 3 7 (96427529165306) true = box27686_25_gram1303_right := by decide +kernel

private def box27686_25_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1303_left.bind (run row27686Orientation.signs 32 0x108381a280727032a281a2713271213032103287218782b6b28585738273b25387a18640b39864876087b58664a55273817321738073a653763287a184a140819831849063703270864063a8608781738073a65360727632a371537170313270))).map Grid.toRows)
private def box27686_25_gram1304_run0 : Option (Grid 12) := box27686_25_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1304_run0_eq : (box27686_25_gram1303_left.bind (run row27686Orientation.signs 32 0x108381a280727032a281a2713271213032103287218782b6b28585738273b25387a18640b39864876087b58664a55273817321738073a653763287a184a140819831849063703270864063a8608781738073a65360727632a371537170313270)) = box27686_25_gram1304_run0 := by decide +kernel

private def box27686_25_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1304_run0.bind (run row27686Orientation.signs 16 0x108381a280727032a281a2713271213032103287218782b6b28585738273b253))).map Grid.toRows)
private def box27686_25_gram1304_run32 : Option (Grid 12) := box27686_25_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1304_run32_eq : (box27686_25_gram1304_run0.bind (run row27686Orientation.signs 16 0x108381a280727032a281a2713271213032103287218782b6b28585738273b253)) = box27686_25_gram1304_run32 := by decide +kernel

private theorem box27686_25_gram1304_run : box27686_25_gram1303_left.bind (run row27686Orientation.signs 48 0x108381a280727032a281a2713271213032103287218782b6b28585738273b25387a18640b39864876087b58664a55273817321738073a653763287a184a140819831849063703270864063a8608781738073a65360727632a371537170313270) = box27686_25_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x108381a280727032a281a2713271213032103287218782b6b28585738273b25387a18640b39864876087b58664a55273817321738073a653763287a184a140819831849063703270864063a8608781738073a65360727632a371537170313270 box27686_25_gram1304_run0_eq (box27686_25_gram1304_run32_eq)

def box27686_25_gram1304 : Tree 12 := .close 48 0x108381a280727032a281a2713271213032103287218782b6b28585738273b25387a18640b39864876087b58664a55273817321738073a653763287a184a140819831849063703270864063a8608781738073a65360727632a371537170313270
private theorem box27686_25_gram1304_checked : box27686_25_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1303_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1304_run (by decide +kernel)

private def box27686_25_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1303_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173b2539253763287a1b7819541983192a0b180637032708640b3a863a8b098b197b58664a5b785a98397839183857352738173a0738073a6536072a37153717031))).map Grid.toRows)
private def box27686_25_gram1305_run0 : Option (Grid 12) := box27686_25_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1305_run0_eq : (box27686_25_gram1303_right.bind (run row27686Orientation.signs 32 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173b2539253763287a1b7819541983192a0b180637032708640b3a863a8b098b197b58664a5b785a98397839183857352738173a0738073a6536072a37153717031)) = box27686_25_gram1305_run0 := by decide +kernel

private def box27686_25_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1305_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173))).map Grid.toRows)
private def box27686_25_gram1305_run32 : Option (Grid 12) := box27686_25_gram1305_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1305_run32_eq : (box27686_25_gram1305_run0.bind (run row27686Orientation.signs 15 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173)) = box27686_25_gram1305_run32 := by decide +kernel

private theorem box27686_25_gram1305_run : box27686_25_gram1303_right.bind (run row27686Orientation.signs 47 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173b2539253763287a1b7819541983192a0b180637032708640b3a863a8b098b197b58664a5b785a98397839183857352738173a0738073a6536072a37153717031) = box27686_25_gram1305_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173b2539253763287a1b7819541983192a0b180637032708640b3a863a8b098b197b58664a5b785a98397839183857352738173a0738073a6536072a37153717031 box27686_25_gram1305_run0_eq (box27686_25_gram1305_run32_eq)

def box27686_25_gram1305 : Tree 12 := .close 47 0x80b990b8b062b281b180b098b297b197608782b697839183827381732173b2539253763287a1b7819541983192a0b180637032708640b3a863a8b098b197b58664a5b785a98397839183857352738173a0738073a6536072a37153717031
private theorem box27686_25_gram1305_checked : box27686_25_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1303_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1305_run (by decide +kernel)

def box27686_25_gram1303 : Tree 12 := .split 50 0xb781a6716370864063a86087b58664a56173a65376534081a67190318490b18063708640b098608764a59183817361738073a653765387a185a184a19831903184906370608791838173765387a14081857154715371617575a184a1a471a371a2716370 3 7 (96427529165306) box27686_25_gram1304 box27686_25_gram1305
private theorem box27686_25_gram1303_checked : box27686_25_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1301_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1303_run box27686_25_gram1303_left_eq box27686_25_gram1303_right_eq box27686_25_gram1304_checked box27686_25_gram1305_checked

def box27686_25_gram1301 : Tree 12 := .split 14 0x608721737653408184906370327080737653607287a175a184a17031 1 10 (38475957199675) box27686_25_gram1302 box27686_25_gram1303
private theorem box27686_25_gram1301_checked : box27686_25_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1299_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1301_run box27686_25_gram1301_left_eq box27686_25_gram1301_right_eq box27686_25_gram1302_checked box27686_25_gram1303_checked

def box27686_25_gram1299 : Tree 12 := .split 20 0x9183b0838173637287a176536372918032709830b3a89287b7838473827381738073a37170313270 1 7 (-38475957199676) box27686_25_gram1300 box27686_25_gram1301
private theorem box27686_25_gram1299_checked : box27686_25_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1298_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1299_run box27686_25_gram1299_left_eq box27686_25_gram1299_right_eq box27686_25_gram1300_checked box27686_25_gram1301_checked

private def box27686_25_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1298_right.bind (run row27686Orientation.signs 30 0xb1979783b1839183817387a1b781b39840819831903180318490b180b098b193b7839183b083817387a198319830b3a8817380739143a37143717031))).map Grid.toRows)
private def box27686_25_gram1306_run0 : Option (Grid 12) := box27686_25_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1306_run0_eq : (box27686_25_gram1298_right.bind (run row27686Orientation.signs 30 0xb1979783b1839183817387a1b781b39840819831903180318490b180b098b193b7839183b083817387a198319830b3a8817380739143a37143717031)) = box27686_25_gram1306_run0 := by decide +kernel

private theorem box27686_25_gram1306_run : box27686_25_gram1298_right.bind (run row27686Orientation.signs 30 0xb1979783b1839183817387a1b781b39840819831903180318490b180b098b193b7839183b083817387a198319830b3a8817380739143a37143717031) = box27686_25_gram1306_run0 :=
  box27686_25_gram1306_run0_eq

private def box27686_25_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1306_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1306_left : Option (Grid 12) := box27686_25_gram1306_leftRows.map Grid.ofRows
private theorem box27686_25_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1306_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1306_left := by decide +kernel

private def box27686_25_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1306_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1306_right : Option (Grid 12) := box27686_25_gram1306_rightRows.map Grid.ofRows
private theorem box27686_25_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1306_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1306_right := by decide +kernel

private def box27686_25_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1306_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_25_gram1307_run0 : Option (Grid 12) := box27686_25_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1307_run0_eq : (box27686_25_gram1306_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_25_gram1307_run0 := by decide +kernel

private theorem box27686_25_gram1307_run : box27686_25_gram1306_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_25_gram1307_run0 :=
  box27686_25_gram1307_run0_eq

def box27686_25_gram1307 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_25_gram1307_checked : box27686_25_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1307_run (by decide +kernel)

private def box27686_25_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1306_right.bind (run row27686Orientation.signs 24 0x98b08073b072b2a1b781a271b1a92173ba81ba71a9713270b197a98397839183817387a1b7817081a371973187317031))).map Grid.toRows)
private def box27686_25_gram1308_run0 : Option (Grid 12) := box27686_25_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1308_run0_eq : (box27686_25_gram1306_right.bind (run row27686Orientation.signs 24 0x98b08073b072b2a1b781a271b1a92173ba81ba71a9713270b197a98397839183817387a1b7817081a371973187317031)) = box27686_25_gram1308_run0 := by decide +kernel

private theorem box27686_25_gram1308_run : box27686_25_gram1306_right.bind (run row27686Orientation.signs 24 0x98b08073b072b2a1b781a271b1a92173ba81ba71a9713270b197a98397839183817387a1b7817081a371973187317031) = box27686_25_gram1308_run0 :=
  box27686_25_gram1308_run0_eq

def box27686_25_gram1308 : Tree 12 := .close 24 0x98b08073b072b2a1b781a271b1a92173ba81ba71a9713270b197a98397839183817387a1b7817081a371973187317031
private theorem box27686_25_gram1308_checked : box27686_25_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1306_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1308_run (by decide +kernel)

def box27686_25_gram1306 : Tree 12 := .split 30 0xb1979783b1839183817387a1b781b39840819831903180318490b180b098b193b7839183b083817387a198319830b3a8817380739143a37143717031 1 7 (-38475957199676) box27686_25_gram1307 box27686_25_gram1308
private theorem box27686_25_gram1306_checked : box27686_25_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1298_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1306_run box27686_25_gram1306_left_eq box27686_25_gram1306_right_eq box27686_25_gram1307_checked box27686_25_gram1308_checked

def box27686_25_gram1298 : Tree 12 := .split 7 0x9830807370818173807387a175a1 3 7 (102330846047587) box27686_25_gram1299 box27686_25_gram1306
theorem box27686_25_gram1298_checked : box27686_25_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1297_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1298_run box27686_25_gram1298_left_eq box27686_25_gram1298_right_eq box27686_25_gram1299_checked box27686_25_gram1306_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
