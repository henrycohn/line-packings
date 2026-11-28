module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram78_left.bind (run row12112Orientation.signs 3 0x728321308632))).map Grid.toRows)
private def box12112_29_gram79_run0 : Option (Grid 12) := box12112_29_gram79_run0Rows.map Grid.ofRows
private theorem box12112_29_gram79_run0_eq : (box12112_29_gram78_left.bind (run row12112Orientation.signs 3 0x728321308632)) = box12112_29_gram79_run0 := by decide +kernel

private theorem box12112_29_gram79_run : box12112_29_gram78_left.bind (run row12112Orientation.signs 3 0x728321308632) = box12112_29_gram79_run0 :=
  box12112_29_gram79_run0_eq

private def box12112_29_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram79_run0 0 0 3 6 (-49098877097051) false).map Grid.toRows)
private def box12112_29_gram79_left : Option (Grid 12) := box12112_29_gram79_leftRows.map Grid.ofRows
private theorem box12112_29_gram79_left_eq : splitChild? row12112Orientation.signs box12112_29_gram79_run0 0 0 3 6 (-49098877097051) false = box12112_29_gram79_left := by decide +kernel

private def box12112_29_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram79_run0 0 0 3 6 (-49098877097051) true).map Grid.toRows)
private def box12112_29_gram79_right : Option (Grid 12) := box12112_29_gram79_rightRows.map Grid.ofRows
private theorem box12112_29_gram79_right_eq : splitChild? row12112Orientation.signs box12112_29_gram79_run0 0 0 3 6 (-49098877097051) true = box12112_29_gram79_right := by decide +kernel

private def box12112_29_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram79_left.bind (run row12112Orientation.signs 32 0x632121306197329697839172936276327132927121303210729892637263716321639172713261322130321063986197938676838673716321636132213063986197328791726172936261307298927692857683867372638632))).map Grid.toRows)
private def box12112_29_gram80_run0 : Option (Grid 12) := box12112_29_gram80_run0Rows.map Grid.ofRows
private theorem box12112_29_gram80_run0_eq : (box12112_29_gram79_left.bind (run row12112Orientation.signs 32 0x632121306197329697839172936276327132927121303210729892637263716321639172713261322130321063986197938676838673716321636132213063986197328791726172936261307298927692857683867372638632)) = box12112_29_gram80_run0 := by decide +kernel

private def box12112_29_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram80_run0.bind (run row12112Orientation.signs 13 0x6321213061973296978391729362763271329271213032107298))).map Grid.toRows)
private def box12112_29_gram80_run32 : Option (Grid 12) := box12112_29_gram80_run32Rows.map Grid.ofRows
private theorem box12112_29_gram80_run32_eq : (box12112_29_gram80_run0.bind (run row12112Orientation.signs 13 0x6321213061973296978391729362763271329271213032107298)) = box12112_29_gram80_run32 := by decide +kernel

private theorem box12112_29_gram80_run : box12112_29_gram79_left.bind (run row12112Orientation.signs 45 0x632121306197329697839172936276327132927121303210729892637263716321639172713261322130321063986197938676838673716321636132213063986197328791726172936261307298927692857683867372638632) = box12112_29_gram80_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x632121306197329697839172936276327132927121303210729892637263716321639172713261322130321063986197938676838673716321636132213063986197328791726172936261307298927692857683867372638632 box12112_29_gram80_run0_eq (box12112_29_gram80_run32_eq)

def box12112_29_gram80 : Tree 12 := .close 45 0x632121306197329697839172936276327132927121303210729892637263716321639172713261322130321063986197938676838673716321636132213063986197328791726172936261307298927692857683867372638632
private theorem box12112_29_gram80_checked : box12112_29_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram79_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram80_run (by decide +kernel)

private def box12112_29_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram79_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_29_gram81_run0 : Option (Grid 12) := box12112_29_gram81_run0Rows.map Grid.ofRows
private theorem box12112_29_gram81_run0_eq : (box12112_29_gram79_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_29_gram81_run0 := by decide +kernel

private theorem box12112_29_gram81_run : box12112_29_gram79_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_29_gram81_run0 :=
  box12112_29_gram81_run0_eq

private def box12112_29_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram81_run0 0 0 2 3 (50066205581345) false).map Grid.toRows)
private def box12112_29_gram81_left : Option (Grid 12) := box12112_29_gram81_leftRows.map Grid.ofRows
private theorem box12112_29_gram81_left_eq : splitChild? row12112Orientation.signs box12112_29_gram81_run0 0 0 2 3 (50066205581345) false = box12112_29_gram81_left := by decide +kernel

private def box12112_29_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram81_run0 0 0 2 3 (50066205581345) true).map Grid.toRows)
private def box12112_29_gram81_right : Option (Grid 12) := box12112_29_gram81_rightRows.map Grid.ofRows
private theorem box12112_29_gram81_right_eq : splitChild? row12112Orientation.signs box12112_29_gram81_run0 0 0 2 3 (50066205581345) true = box12112_29_gram81_right := by decide +kernel

private def box12112_29_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram81_left.bind (run row12112Orientation.signs 3 0x904172832130))).map Grid.toRows)
private def box12112_29_gram82_run0 : Option (Grid 12) := box12112_29_gram82_run0Rows.map Grid.ofRows
private theorem box12112_29_gram82_run0_eq : (box12112_29_gram81_left.bind (run row12112Orientation.signs 3 0x904172832130)) = box12112_29_gram82_run0 := by decide +kernel

private theorem box12112_29_gram82_run : box12112_29_gram81_left.bind (run row12112Orientation.signs 3 0x904172832130) = box12112_29_gram82_run0 :=
  box12112_29_gram82_run0_eq

private def box12112_29_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram82_run0 0 0 2 8 (-174664788465049) false).map Grid.toRows)
private def box12112_29_gram82_left : Option (Grid 12) := box12112_29_gram82_leftRows.map Grid.ofRows
private theorem box12112_29_gram82_left_eq : splitChild? row12112Orientation.signs box12112_29_gram82_run0 0 0 2 8 (-174664788465049) false = box12112_29_gram82_left := by decide +kernel

private def box12112_29_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram82_run0 0 0 2 8 (-174664788465049) true).map Grid.toRows)
private def box12112_29_gram82_right : Option (Grid 12) := box12112_29_gram82_rightRows.map Grid.ofRows
private theorem box12112_29_gram82_right_eq : splitChild? row12112Orientation.signs box12112_29_gram82_run0 0 0 2 8 (-174664788465049) true = box12112_29_gram82_right := by decide +kernel

private def box12112_29_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram82_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_29_gram83_run0 : Option (Grid 12) := box12112_29_gram83_run0Rows.map Grid.ofRows
private theorem box12112_29_gram83_run0_eq : (box12112_29_gram82_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_29_gram83_run0 := by decide +kernel

private theorem box12112_29_gram83_run : box12112_29_gram82_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_29_gram83_run0 :=
  box12112_29_gram83_run0_eq

def box12112_29_gram83 : Tree 12 := .close 1 0x8120
private theorem box12112_29_gram83_checked : box12112_29_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram82_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram83_run (by decide +kernel)

private def box12112_29_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram82_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_29_gram84_run0 : Option (Grid 12) := box12112_29_gram84_run0Rows.map Grid.ofRows
private theorem box12112_29_gram84_run0_eq : (box12112_29_gram82_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_29_gram84_run0 := by decide +kernel

private theorem box12112_29_gram84_run : box12112_29_gram82_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_29_gram84_run0 :=
  box12112_29_gram84_run0_eq

private def box12112_29_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram84_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram84_left : Option (Grid 12) := box12112_29_gram84_leftRows.map Grid.ofRows
private theorem box12112_29_gram84_left_eq : splitChild? row12112Orientation.signs box12112_29_gram84_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram84_left := by decide +kernel

private def box12112_29_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram84_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram84_right : Option (Grid 12) := box12112_29_gram84_rightRows.map Grid.ofRows
private theorem box12112_29_gram84_right_eq : splitChild? row12112Orientation.signs box12112_29_gram84_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram84_right := by decide +kernel

private def box12112_29_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram84_left.bind (run row12112Orientation.signs 32 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b3726031849021303210429665328132613280327032603264814081927184902130321040819071816371632163849132106197b27691769076b263816371632163706361328032703260324391907160316197936595826582b3729172617271329286b37676838673b26372638632))).map Grid.toRows)
private def box12112_29_gram85_run0 : Option (Grid 12) := box12112_29_gram85_run0Rows.map Grid.ofRows
private theorem box12112_29_gram85_run0_eq : (box12112_29_gram84_left.bind (run row12112Orientation.signs 32 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b3726031849021303210429665328132613280327032603264814081927184902130321040819071816371632163849132106197b27691769076b263816371632163706361328032703260324391907160316197936595826582b3729172617271329286b37676838673b26372638632)) = box12112_29_gram85_run0 := by decide +kernel

private def box12112_29_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram85_run0.bind (run row12112Orientation.signs 32 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b37260318490213032104296653281326132803270326032648140819271849021303210408190718163716321638491))).map Grid.toRows)
private def box12112_29_gram85_run32 : Option (Grid 12) := box12112_29_gram85_run32Rows.map Grid.ofRows
private theorem box12112_29_gram85_run32_eq : (box12112_29_gram85_run0.bind (run row12112Orientation.signs 32 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b37260318490213032104296653281326132803270326032648140819271849021303210408190718163716321638491)) = box12112_29_gram85_run32 := by decide +kernel

private def box12112_29_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram85_run32.bind (run row12112Orientation.signs 22 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365))).map Grid.toRows)
private def box12112_29_gram85_run64 : Option (Grid 12) := box12112_29_gram85_run64Rows.map Grid.ofRows
private theorem box12112_29_gram85_run64_eq : (box12112_29_gram85_run32.bind (run row12112Orientation.signs 22 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365)) = box12112_29_gram85_run64 := by decide +kernel

private theorem box12112_29_gram85_run : box12112_29_gram84_left.bind (run row12112Orientation.signs 86 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b3726031849021303210429665328132613280327032603264814081927184902130321040819071816371632163849132106197b27691769076b263816371632163706361328032703260324391907160316197936595826582b3729172617271329286b37676838673b26372638632) = box12112_29_gram85_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b3726031849021303210429665328132613280327032603264814081927184902130321040819071816371632163849132106197b27691769076b263816371632163706361328032703260324391907160316197936595826582b3729172617271329286b37676838673b26372638632 box12112_29_gram85_run0_eq (run_from_eq row12112Orientation.signs 32 22 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b37260318490213032104296653281326132803270326032648140819271849021303210408190718163716321638491 box12112_29_gram85_run32_eq (box12112_29_gram85_run64_eq))

private def box12112_29_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram85_run64 0 0 2 3 (38195002173252) false).map Grid.toRows)
private def box12112_29_gram85_left : Option (Grid 12) := box12112_29_gram85_leftRows.map Grid.ofRows
private theorem box12112_29_gram85_left_eq : splitChild? row12112Orientation.signs box12112_29_gram85_run64 0 0 2 3 (38195002173252) false = box12112_29_gram85_left := by decide +kernel

private def box12112_29_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram85_run64 0 0 2 3 (38195002173252) true).map Grid.toRows)
private def box12112_29_gram85_right : Option (Grid 12) := box12112_29_gram85_rightRows.map Grid.ofRows
private theorem box12112_29_gram85_right_eq : splitChild? row12112Orientation.signs box12112_29_gram85_run64 0 0 2 3 (38195002173252) true = box12112_29_gram85_right := by decide +kernel

private def box12112_29_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram85_left.bind (run row12112Orientation.signs 32 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a3416031432184904398a3b761978196917690769365a194a984728342637163216395825382b3726532a132813261328032703260326481408192719071a341a721432184902130))).map Grid.toRows)
private def box12112_29_gram86_run0 : Option (Grid 12) := box12112_29_gram86_run0Rows.map Grid.ofRows
private theorem box12112_29_gram86_run0_eq : (box12112_29_gram85_left.bind (run row12112Orientation.signs 32 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a3416031432184904398a3b761978196917690769365a194a984728342637163216395825382b3726532a132813261328032703260326481408192719071a341a721432184902130)) = box12112_29_gram86_run0 := by decide +kernel

private def box12112_29_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram86_run0.bind (run row12112Orientation.signs 32 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a341603143218490))).map Grid.toRows)
private def box12112_29_gram86_run32 : Option (Grid 12) := box12112_29_gram86_run32Rows.map Grid.ofRows
private theorem box12112_29_gram86_run32_eq : (box12112_29_gram86_run0.bind (run row12112Orientation.signs 32 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a341603143218490)) = box12112_29_gram86_run32 := by decide +kernel

private def box12112_29_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram86_run32.bind (run row12112Orientation.signs 14 0xa653a643a3724372a742a342743264714271436174ba649861979176))).map Grid.toRows)
private def box12112_29_gram86_run64 : Option (Grid 12) := box12112_29_gram86_run64Rows.map Grid.ofRows
private theorem box12112_29_gram86_run64_eq : (box12112_29_gram86_run32.bind (run row12112Orientation.signs 14 0xa653a643a3724372a742a342743264714271436174ba649861979176)) = box12112_29_gram86_run64 := by decide +kernel

private theorem box12112_29_gram86_run : box12112_29_gram85_left.bind (run row12112Orientation.signs 78 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a3416031432184904398a3b761978196917690769365a194a984728342637163216395825382b3726532a132813261328032703260326481408192719071a341a721432184902130) = box12112_29_gram86_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a3416031432184904398a3b761978196917690769365a194a984728342637163216395825382b3726532a132813261328032703260326481408192719071a341a721432184902130 box12112_29_gram86_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a341603143218490 box12112_29_gram86_run32_eq (box12112_29_gram86_run64_eq))

def box12112_29_gram86 : Tree 12 := .close 78 0xa653a643a3724372a742a342743264714271436174ba649861979176978374834263a253a632b4324361a721a321849064984398619790769365978321637063a25376326532a132713270326481428140819071a3416031432184904398a3b761978196917690769365a194a984728342637163216395825382b3726532a132813261328032703260326481408192719071a341a721432184902130
private theorem box12112_29_gram86_checked : box12112_29_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram85_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram86_run (by decide +kernel)

private def box12112_29_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram85_right.bind (run row12112Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12112_29_gram87_run0 : Option (Grid 12) := box12112_29_gram87_run0Rows.map Grid.ofRows
private theorem box12112_29_gram87_run0_eq : (box12112_29_gram85_right.bind (run row12112Orientation.signs 1 0x3120)) = box12112_29_gram87_run0 := by decide +kernel

private theorem box12112_29_gram87_run : box12112_29_gram85_right.bind (run row12112Orientation.signs 1 0x3120) = box12112_29_gram87_run0 :=
  box12112_29_gram87_run0_eq

def box12112_29_gram87 : Tree 12 := .close 1 0x3120
private theorem box12112_29_gram87_checked : box12112_29_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram87_run (by decide +kernel)

def box12112_29_gram85 : Tree 12 := .split 86 0x64984398a3b761979076a194a98497837283b263816371632163b372a7218490213032106197917690769365a194a9847283b2637163216370639582b3726031849021303210429665328132613280327032603264814081927184902130321040819071816371632163849132106197b27691769076b263816371632163706361328032703260324391907160316197936595826582b3729172617271329286b37676838673b26372638632 2 3 (38195002173252) box12112_29_gram86 box12112_29_gram87
private theorem box12112_29_gram85_checked : box12112_29_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram84_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram85_run box12112_29_gram85_left_eq box12112_29_gram85_right_eq box12112_29_gram86_checked box12112_29_gram87_checked

private def box12112_29_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram84_right.bind (run row12112Orientation.signs 3 0x768386737263))).map Grid.toRows)
private def box12112_29_gram88_run0 : Option (Grid 12) := box12112_29_gram88_run0Rows.map Grid.ofRows
private theorem box12112_29_gram88_run0_eq : (box12112_29_gram84_right.bind (run row12112Orientation.signs 3 0x768386737263)) = box12112_29_gram88_run0 := by decide +kernel

private theorem box12112_29_gram88_run : box12112_29_gram84_right.bind (run row12112Orientation.signs 3 0x768386737263) = box12112_29_gram88_run0 :=
  box12112_29_gram88_run0_eq

private def box12112_29_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram88_run0 0 0 2 3 (39696665122592) false).map Grid.toRows)
private def box12112_29_gram88_left : Option (Grid 12) := box12112_29_gram88_leftRows.map Grid.ofRows
private theorem box12112_29_gram88_left_eq : splitChild? row12112Orientation.signs box12112_29_gram88_run0 0 0 2 3 (39696665122592) false = box12112_29_gram88_left := by decide +kernel

private def box12112_29_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram88_run0 0 0 2 3 (39696665122592) true).map Grid.toRows)
private def box12112_29_gram88_right : Option (Grid 12) := box12112_29_gram88_rightRows.map Grid.ofRows
private theorem box12112_29_gram88_right_eq : splitChild? row12112Orientation.signs box12112_29_gram88_run0 0 0 2 3 (39696665122592) true = box12112_29_gram88_right := by decide +kernel

private def box12112_29_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram88_left.bind (run row12112Orientation.signs 29 0xb372403184914391907191769365b263816371639582813261979176716321637632703261979176728375639172506265327132613260322130))).map Grid.toRows)
private def box12112_29_gram89_run0 : Option (Grid 12) := box12112_29_gram89_run0Rows.map Grid.ofRows
private theorem box12112_29_gram89_run0_eq : (box12112_29_gram88_left.bind (run row12112Orientation.signs 29 0xb372403184914391907191769365b263816371639582813261979176716321637632703261979176728375639172506265327132613260322130)) = box12112_29_gram89_run0 := by decide +kernel

private theorem box12112_29_gram89_run : box12112_29_gram88_left.bind (run row12112Orientation.signs 29 0xb372403184914391907191769365b263816371639582813261979176716321637632703261979176728375639172506265327132613260322130) = box12112_29_gram89_run0 :=
  box12112_29_gram89_run0_eq

private def box12112_29_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram89_run0 0 0 2 8 (-167309273455639) false).map Grid.toRows)
private def box12112_29_gram89_left : Option (Grid 12) := box12112_29_gram89_leftRows.map Grid.ofRows
private theorem box12112_29_gram89_left_eq : splitChild? row12112Orientation.signs box12112_29_gram89_run0 0 0 2 8 (-167309273455639) false = box12112_29_gram89_left := by decide +kernel

private def box12112_29_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram89_run0 0 0 2 8 (-167309273455639) true).map Grid.toRows)
private def box12112_29_gram89_right : Option (Grid 12) := box12112_29_gram89_rightRows.map Grid.ofRows
private theorem box12112_29_gram89_right_eq : splitChild? row12112Orientation.signs box12112_29_gram89_run0 0 0 2 8 (-167309273455639) true = box12112_29_gram89_right := by decide +kernel

private def box12112_29_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram89_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_29_gram90_run0 : Option (Grid 12) := box12112_29_gram90_run0Rows.map Grid.ofRows
private theorem box12112_29_gram90_run0_eq : (box12112_29_gram89_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_29_gram90_run0 := by decide +kernel

private theorem box12112_29_gram90_run : box12112_29_gram89_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_29_gram90_run0 :=
  box12112_29_gram90_run0_eq

def box12112_29_gram90 : Tree 12 := .close 1 0x8120
private theorem box12112_29_gram90_checked : box12112_29_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram90_run (by decide +kernel)

private def box12112_29_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram89_right.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a9849783426381632163907143616031849042804310439861979176936590659783958275827132703264814081927190716031849072859365906595827582653271327032408192719286728575825382508281328032))).map Grid.toRows)
private def box12112_29_gram91_run0 : Option (Grid 12) := box12112_29_gram91_run0Rows.map Grid.ofRows
private theorem box12112_29_gram91_run0_eq : (box12112_29_gram89_right.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a9849783426381632163907143616031849042804310439861979176936590659783958275827132703264814081927190716031849072859365906595827582653271327032408192719286728575825382508281328032)) = box12112_29_gram91_run0 := by decide +kernel

private def box12112_29_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram91_run0.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a98497834263816321639071436160318490428043104398))).map Grid.toRows)
private def box12112_29_gram91_run32 : Option (Grid 12) := box12112_29_gram91_run32Rows.map Grid.ofRows
private theorem box12112_29_gram91_run32_eq : (box12112_29_gram91_run0.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a98497834263816321639071436160318490428043104398)) = box12112_29_gram91_run32 := by decide +kernel

private def box12112_29_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram91_run32.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263))).map Grid.toRows)
private def box12112_29_gram91_run64 : Option (Grid 12) := box12112_29_gram91_run64Rows.map Grid.ofRows
private theorem box12112_29_gram91_run64_eq : (box12112_29_gram91_run32.bind (run row12112Orientation.signs 32 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263)) = box12112_29_gram91_run64 := by decide +kernel

private def box12112_29_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram91_run64.bind (run row12112Orientation.signs 16 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163))).map Grid.toRows)
private def box12112_29_gram91_run96 : Option (Grid 12) := box12112_29_gram91_run96Rows.map Grid.ofRows
private theorem box12112_29_gram91_run96_eq : (box12112_29_gram91_run64.bind (run row12112Orientation.signs 16 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163)) = box12112_29_gram91_run96 := by decide +kernel

private theorem box12112_29_gram91_run : box12112_29_gram89_right.bind (run row12112Orientation.signs 112 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a9849783426381632163907143616031849042804310439861979176936590659783958275827132703264814081927190716031849072859365906595827582653271327032408192719286728575825382508281328032) = box12112_29_gram91_run96 :=
  run_from_eq row12112Orientation.signs 32 80 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a9849783426381632163907143616031849042804310439861979176936590659783958275827132703264814081927190716031849072859365906595827582653271327032408192719286728575825382508281328032 box12112_29_gram91_run0_eq (run_from_eq row12112Orientation.signs 32 48 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a98497834263816321639071436160318490428043104398 box12112_29_gram91_run32_eq (run_from_eq row12112Orientation.signs 32 16 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263 box12112_29_gram91_run64_eq (box12112_29_gram91_run96_eq)))

private def box12112_29_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram91_run96 0 0 3 6 (-31478765812536) false).map Grid.toRows)
private def box12112_29_gram91_left : Option (Grid 12) := box12112_29_gram91_leftRows.map Grid.ofRows
private theorem box12112_29_gram91_left_eq : splitChild? row12112Orientation.signs box12112_29_gram91_run96 0 0 3 6 (-31478765812536) false = box12112_29_gram91_left := by decide +kernel

private def box12112_29_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram91_run96 0 0 3 6 (-31478765812536) true).map Grid.toRows)
private def box12112_29_gram91_right : Option (Grid 12) := box12112_29_gram91_rightRows.map Grid.ofRows
private theorem box12112_29_gram91_right_eq : splitChild? row12112Orientation.signs box12112_29_gram91_run96 0 0 3 6 (-31478765812536) true = box12112_29_gram91_right := by decide +kernel

private def box12112_29_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram91_left.bind (run row12112Orientation.signs 10 0x719691a4a972a1329286a253a3728632a721a321))).map Grid.toRows)
private def box12112_29_gram92_run0 : Option (Grid 12) := box12112_29_gram92_run0Rows.map Grid.ofRows
private theorem box12112_29_gram92_run0_eq : (box12112_29_gram91_left.bind (run row12112Orientation.signs 10 0x719691a4a972a1329286a253a3728632a721a321)) = box12112_29_gram92_run0 := by decide +kernel

private theorem box12112_29_gram92_run : box12112_29_gram91_left.bind (run row12112Orientation.signs 10 0x719691a4a972a1329286a253a3728632a721a321) = box12112_29_gram92_run0 :=
  box12112_29_gram92_run0_eq

def box12112_29_gram92 : Tree 12 := .close 10 0x719691a4a972a1329286a253a3728632a721a321
private theorem box12112_29_gram92_checked : box12112_29_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram92_run (by decide +kernel)

private def box12112_29_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram91_right.bind (run row12112Orientation.signs 18 0x719691a4a972a732a132a3219286a19476838673a1632163a953a653a253a372a721a321))).map Grid.toRows)
private def box12112_29_gram93_run0 : Option (Grid 12) := box12112_29_gram93_run0Rows.map Grid.ofRows
private theorem box12112_29_gram93_run0_eq : (box12112_29_gram91_right.bind (run row12112Orientation.signs 18 0x719691a4a972a732a132a3219286a19476838673a1632163a953a653a253a372a721a321)) = box12112_29_gram93_run0 := by decide +kernel

private theorem box12112_29_gram93_run : box12112_29_gram91_right.bind (run row12112Orientation.signs 18 0x719691a4a972a732a132a3219286a19476838673a1632163a953a653a253a372a721a321) = box12112_29_gram93_run0 :=
  box12112_29_gram93_run0_eq

def box12112_29_gram93 : Tree 12 := .close 18 0x719691a4a972a732a132a3219286a19476838673a1632163a953a653a253a372a721a321
private theorem box12112_29_gram93_checked : box12112_29_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram93_run (by decide +kernel)

def box12112_29_gram91 : Tree 12 := .split 112 0xa253a321a253a172a341a721a172a253a341a721a1727132a721432142632163a253a341432164804398a3b761979365a194a9849783426321639582a172713240819271a721432184906480439861979176a285a87593659065a194a9844263816321639582a17271324081927190716031a721432184906480439861979176a28572859065a194a9849783426381632163907143616031849042804310439861979176936590659783958275827132703264814081927190716031849072859365906595827582653271327032408192719286728575825382508281328032 3 6 (-31478765812536) box12112_29_gram92 box12112_29_gram93
private theorem box12112_29_gram91_checked : box12112_29_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram89_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram91_run box12112_29_gram91_left_eq box12112_29_gram91_right_eq box12112_29_gram92_checked box12112_29_gram93_checked

def box12112_29_gram89 : Tree 12 := .split 29 0xb372403184914391907191769365b263816371639582813261979176716321637632703261979176728375639172506265327132613260322130 2 8 (-167309273455639) box12112_29_gram90 box12112_29_gram91
private theorem box12112_29_gram89_checked : box12112_29_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram89_run box12112_29_gram89_left_eq box12112_29_gram89_right_eq box12112_29_gram90_checked box12112_29_gram91_checked

private def box12112_29_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram88_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram94_run0 : Option (Grid 12) := box12112_29_gram94_run0Rows.map Grid.ofRows
private theorem box12112_29_gram94_run0_eq : (box12112_29_gram88_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram94_run0 := by decide +kernel

private theorem box12112_29_gram94_run : box12112_29_gram88_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram94_run0 :=
  box12112_29_gram94_run0_eq

def box12112_29_gram94 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram94_checked : box12112_29_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram88_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram94_run (by decide +kernel)

def box12112_29_gram88 : Tree 12 := .split 3 0x768386737263 2 3 (39696665122592) box12112_29_gram89 box12112_29_gram94
private theorem box12112_29_gram88_checked : box12112_29_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram84_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram88_run box12112_29_gram88_left_eq box12112_29_gram88_right_eq box12112_29_gram89_checked box12112_29_gram94_checked

def box12112_29_gram84 : Tree 12 := .split 1 0xa285 3 6 (-37352136240708) box12112_29_gram85 box12112_29_gram88
private theorem box12112_29_gram84_checked : box12112_29_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram84_run box12112_29_gram84_left_eq box12112_29_gram84_right_eq box12112_29_gram85_checked box12112_29_gram88_checked

def box12112_29_gram82 : Tree 12 := .split 3 0x904172832130 2 8 (-174664788465049) box12112_29_gram83 box12112_29_gram84
private theorem box12112_29_gram82_checked : box12112_29_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram82_run box12112_29_gram82_left_eq box12112_29_gram82_right_eq box12112_29_gram83_checked box12112_29_gram84_checked

private def box12112_29_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram81_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram95_run0 : Option (Grid 12) := box12112_29_gram95_run0Rows.map Grid.ofRows
private theorem box12112_29_gram95_run0_eq : (box12112_29_gram81_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram95_run0 := by decide +kernel

private theorem box12112_29_gram95_run : box12112_29_gram81_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram95_run0 :=
  box12112_29_gram95_run0_eq

def box12112_29_gram95 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram95_checked : box12112_29_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram81_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram95_run (by decide +kernel)

def box12112_29_gram81 : Tree 12 := .split 1 0x6130 2 3 (50066205581345) box12112_29_gram82 box12112_29_gram95
private theorem box12112_29_gram81_checked : box12112_29_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram81_run box12112_29_gram81_left_eq box12112_29_gram81_right_eq box12112_29_gram82_checked box12112_29_gram95_checked

def box12112_29_gram79 : Tree 12 := .split 3 0x728321308632 3 6 (-49098877097051) box12112_29_gram80 box12112_29_gram81
theorem box12112_29_gram79_checked : box12112_29_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram78_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram79_run box12112_29_gram79_left_eq box12112_29_gram79_right_eq box12112_29_gram80_checked box12112_29_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
