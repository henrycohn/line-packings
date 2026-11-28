module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram84_left.bind (run row12112Orientation.signs 3 0x213072838632))).map Grid.toRows)
private def box12112_26_gram85_run0 : Option (Grid 12) := box12112_26_gram85_run0Rows.map Grid.ofRows
private theorem box12112_26_gram85_run0_eq : (box12112_26_gram84_left.bind (run row12112Orientation.signs 3 0x213072838632)) = box12112_26_gram85_run0 := by decide +kernel

private theorem box12112_26_gram85_run : box12112_26_gram84_left.bind (run row12112Orientation.signs 3 0x213072838632) = box12112_26_gram85_run0 :=
  box12112_26_gram85_run0_eq

private def box12112_26_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram85_run0 0 0 3 6 (-50643487233730) false).map Grid.toRows)
private def box12112_26_gram85_left : Option (Grid 12) := box12112_26_gram85_leftRows.map Grid.ofRows
private theorem box12112_26_gram85_left_eq : splitChild? row12112Orientation.signs box12112_26_gram85_run0 0 0 3 6 (-50643487233730) false = box12112_26_gram85_left := by decide +kernel

private def box12112_26_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram85_run0 0 0 3 6 (-50643487233730) true).map Grid.toRows)
private def box12112_26_gram85_right : Option (Grid 12) := box12112_26_gram85_rightRows.map Grid.ofRows
private theorem box12112_26_gram85_right_eq : splitChild? row12112Orientation.signs box12112_26_gram85_run0 0 0 3 6 (-50643487233730) true = box12112_26_gram85_right := by decide +kernel

private def box12112_26_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram85_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032107263716321639172763271326132213032106398867321632130639861973287917261729362613072982197927692857683867372638632))).map Grid.toRows)
private def box12112_26_gram86_run0 : Option (Grid 12) := box12112_26_gram86_run0Rows.map Grid.ofRows
private theorem box12112_26_gram86_run0_eq : (box12112_26_gram85_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032107263716321639172763271326132213032106398867321632130639861973287917261729362613072982197927692857683867372638632)) = box12112_26_gram86_run0 := by decide +kernel

private def box12112_26_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram86_run0.bind (run row12112Orientation.signs 2 0x32969263))).map Grid.toRows)
private def box12112_26_gram86_run32 : Option (Grid 12) := box12112_26_gram86_run32Rows.map Grid.ofRows
private theorem box12112_26_gram86_run32_eq : (box12112_26_gram86_run0.bind (run row12112Orientation.signs 2 0x32969263)) = box12112_26_gram86_run32 := by decide +kernel

private theorem box12112_26_gram86_run : box12112_26_gram85_left.bind (run row12112Orientation.signs 34 0x3296926393629271213032107263716321639172763271326132213032106398867321632130639861973287917261729362613072982197927692857683867372638632) = box12112_26_gram86_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x3296926393629271213032107263716321639172763271326132213032106398867321632130639861973287917261729362613072982197927692857683867372638632 box12112_26_gram86_run0_eq (box12112_26_gram86_run32_eq)

def box12112_26_gram86 : Tree 12 := .close 34 0x3296926393629271213032107263716321639172763271326132213032106398867321632130639861973287917261729362613072982197927692857683867372638632
private theorem box12112_26_gram86_checked : box12112_26_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram85_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram86_run (by decide +kernel)

private def box12112_26_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram85_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_26_gram87_run0 : Option (Grid 12) := box12112_26_gram87_run0Rows.map Grid.ofRows
private theorem box12112_26_gram87_run0_eq : (box12112_26_gram85_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_26_gram87_run0 := by decide +kernel

private theorem box12112_26_gram87_run : box12112_26_gram85_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_26_gram87_run0 :=
  box12112_26_gram87_run0_eq

private def box12112_26_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram87_run0 0 0 2 3 (48982916346569) false).map Grid.toRows)
private def box12112_26_gram87_left : Option (Grid 12) := box12112_26_gram87_leftRows.map Grid.ofRows
private theorem box12112_26_gram87_left_eq : splitChild? row12112Orientation.signs box12112_26_gram87_run0 0 0 2 3 (48982916346569) false = box12112_26_gram87_left := by decide +kernel

private def box12112_26_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram87_run0 0 0 2 3 (48982916346569) true).map Grid.toRows)
private def box12112_26_gram87_right : Option (Grid 12) := box12112_26_gram87_rightRows.map Grid.ofRows
private theorem box12112_26_gram87_right_eq : splitChild? row12112Orientation.signs box12112_26_gram87_run0 0 0 2 3 (48982916346569) true = box12112_26_gram87_right := by decide +kernel

private def box12112_26_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram87_left.bind (run row12112Orientation.signs 3 0x728365322130))).map Grid.toRows)
private def box12112_26_gram88_run0 : Option (Grid 12) := box12112_26_gram88_run0Rows.map Grid.ofRows
private theorem box12112_26_gram88_run0_eq : (box12112_26_gram87_left.bind (run row12112Orientation.signs 3 0x728365322130)) = box12112_26_gram88_run0 := by decide +kernel

private theorem box12112_26_gram88_run : box12112_26_gram87_left.bind (run row12112Orientation.signs 3 0x728365322130) = box12112_26_gram88_run0 :=
  box12112_26_gram88_run0_eq

private def box12112_26_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram88_run0 0 0 2 8 (-176767175693533) false).map Grid.toRows)
private def box12112_26_gram88_left : Option (Grid 12) := box12112_26_gram88_leftRows.map Grid.ofRows
private theorem box12112_26_gram88_left_eq : splitChild? row12112Orientation.signs box12112_26_gram88_run0 0 0 2 8 (-176767175693533) false = box12112_26_gram88_left := by decide +kernel

private def box12112_26_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram88_run0 0 0 2 8 (-176767175693533) true).map Grid.toRows)
private def box12112_26_gram88_right : Option (Grid 12) := box12112_26_gram88_rightRows.map Grid.ofRows
private theorem box12112_26_gram88_right_eq : splitChild? row12112Orientation.signs box12112_26_gram88_run0 0 0 2 8 (-176767175693533) true = box12112_26_gram88_right := by decide +kernel

private def box12112_26_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram88_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram89_run0 : Option (Grid 12) := box12112_26_gram89_run0Rows.map Grid.ofRows
private theorem box12112_26_gram89_run0_eq : (box12112_26_gram88_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram89_run0 := by decide +kernel

private theorem box12112_26_gram89_run : box12112_26_gram88_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram89_run0 :=
  box12112_26_gram89_run0_eq

def box12112_26_gram89 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram89_checked : box12112_26_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram88_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram89_run (by decide +kernel)

private def box12112_26_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram88_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285))).map Grid.toRows)
private def box12112_26_gram90_run0 : Option (Grid 12) := box12112_26_gram90_run0Rows.map Grid.ofRows
private theorem box12112_26_gram90_run0_eq : (box12112_26_gram88_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285)) = box12112_26_gram90_run0 := by decide +kernel

private theorem box12112_26_gram90_run : box12112_26_gram88_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285) = box12112_26_gram90_run0 :=
  box12112_26_gram90_run0_eq

private def box12112_26_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram90_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram90_left : Option (Grid 12) := box12112_26_gram90_leftRows.map Grid.ofRows
private theorem box12112_26_gram90_left_eq : splitChild? row12112Orientation.signs box12112_26_gram90_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram90_left := by decide +kernel

private def box12112_26_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram90_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram90_right : Option (Grid 12) := box12112_26_gram90_rightRows.map Grid.ofRows
private theorem box12112_26_gram90_right_eq : splitChild? row12112Orientation.signs box12112_26_gram90_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram90_right := by decide +kernel

private def box12112_26_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram90_left.bind (run row12112Orientation.signs 9 0xa194b17391729286b3767683867372638632))).map Grid.toRows)
private def box12112_26_gram91_run0 : Option (Grid 12) := box12112_26_gram91_run0Rows.map Grid.ofRows
private theorem box12112_26_gram91_run0_eq : (box12112_26_gram90_left.bind (run row12112Orientation.signs 9 0xa194b17391729286b3767683867372638632)) = box12112_26_gram91_run0 := by decide +kernel

private theorem box12112_26_gram91_run : box12112_26_gram90_left.bind (run row12112Orientation.signs 9 0xa194b17391729286b3767683867372638632) = box12112_26_gram91_run0 :=
  box12112_26_gram91_run0_eq

private def box12112_26_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram91_run0 0 0 2 3 (38332604224448) false).map Grid.toRows)
private def box12112_26_gram91_left : Option (Grid 12) := box12112_26_gram91_leftRows.map Grid.ofRows
private theorem box12112_26_gram91_left_eq : splitChild? row12112Orientation.signs box12112_26_gram91_run0 0 0 2 3 (38332604224448) false = box12112_26_gram91_left := by decide +kernel

private def box12112_26_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram91_run0 0 0 2 3 (38332604224448) true).map Grid.toRows)
private def box12112_26_gram91_right : Option (Grid 12) := box12112_26_gram91_rightRows.map Grid.ofRows
private theorem box12112_26_gram91_right_eq : splitChild? row12112Orientation.signs box12112_26_gram91_run0 0 0 2 3 (38332604224448) true = box12112_26_gram91_right := by decide +kernel

private def box12112_26_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram91_left.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376b276917693659783b263716321639582b3727632653270328491439192716197917693657283b263816395825382b37265328132713261328032603292712130))).map Grid.toRows)
private def box12112_26_gram92_run0 : Option (Grid 12) := box12112_26_gram92_run0Rows.map Grid.ofRows
private theorem box12112_26_gram92_run0_eq : (box12112_26_gram91_left.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376b276917693659783b263716321639582b3727632653270328491439192716197917693657283b263816395825382b37265328132713261328032603292712130)) = box12112_26_gram92_run0 := by decide +kernel

private def box12112_26_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram92_run0.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376))).map Grid.toRows)
private def box12112_26_gram92_run32 : Option (Grid 12) := box12112_26_gram92_run32Rows.map Grid.ofRows
private theorem box12112_26_gram92_run32_eq : (box12112_26_gram92_run0.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376)) = box12112_26_gram92_run32 := by decide +kernel

private def box12112_26_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram92_run32.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361))).map Grid.toRows)
private def box12112_26_gram92_run64 : Option (Grid 12) := box12112_26_gram92_run64Rows.map Grid.ofRows
private theorem box12112_26_gram92_run64_eq : (box12112_26_gram92_run32.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361)) = box12112_26_gram92_run64 := by decide +kernel

private def box12112_26_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram92_run64.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263))).map Grid.toRows)
private def box12112_26_gram92_run96 : Option (Grid 12) := box12112_26_gram92_run96Rows.map Grid.ofRows
private theorem box12112_26_gram92_run96_eq : (box12112_26_gram92_run64.bind (run row12112Orientation.signs 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263)) = box12112_26_gram92_run96 := by decide +kernel

private theorem box12112_26_gram92_run : box12112_26_gram91_left.bind (run row12112Orientation.signs 128 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376b276917693659783b263716321639582b3727632653270328491439192716197917693657283b263816395825382b37265328132713261328032603292712130) = box12112_26_gram92_run96 :=
  run_from_eq row12112Orientation.signs 32 96 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376b276917693659783b263716321639582b3727632653270328491439192716197917693657283b263816395825382b37265328132713261328032603292712130 box12112_26_gram92_run0_eq (run_from_eq row12112Orientation.signs 32 64 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376 box12112_26_gram92_run32_eq (run_from_eq row12112Orientation.signs 32 32 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361 box12112_26_gram92_run64_eq (box12112_26_gram92_run96_eq)))

def box12112_26_gram92 : Tree 12 := .close 128 0x42a742a572a4a274a76442a3748354634263a653a253a3724372a632647142714361a721a321849074ba6498a1b761979076b1a4a194a9849783b48374834263916321637063a253b372a172b13271324361a3416031a721849043986197907693659783b26321637063a2539582a132713264916481408192719071b8614361a34160318490648042804398a3b76197819690769365978391637163216370639582b372b172a172b1328132713284914081927190714361a72161978196b376b276917693659783b263716321639582b3727632653270328491439192716197917693657283b263816395825382b37265328132713261328032603292712130
private theorem box12112_26_gram92_checked : box12112_26_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram92_run (by decide +kernel)

private def box12112_26_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram91_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram93_run0 : Option (Grid 12) := box12112_26_gram93_run0Rows.map Grid.ofRows
private theorem box12112_26_gram93_run0_eq : (box12112_26_gram91_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram93_run0 := by decide +kernel

private theorem box12112_26_gram93_run : box12112_26_gram91_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram93_run0 :=
  box12112_26_gram93_run0_eq

def box12112_26_gram93 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram93_checked : box12112_26_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram93_run (by decide +kernel)

def box12112_26_gram91 : Tree 12 := .split 9 0xa194b17391729286b3767683867372638632 2 3 (38332604224448) box12112_26_gram92 box12112_26_gram93
private theorem box12112_26_gram91_checked : box12112_26_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram91_run box12112_26_gram91_left_eq box12112_26_gram91_right_eq box12112_26_gram92_checked box12112_26_gram93_checked

private def box12112_26_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram90_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_26_gram94_run0 : Option (Grid 12) := box12112_26_gram94_run0Rows.map Grid.ofRows
private theorem box12112_26_gram94_run0_eq : (box12112_26_gram90_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_26_gram94_run0 := by decide +kernel

private theorem box12112_26_gram94_run : box12112_26_gram90_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_26_gram94_run0 :=
  box12112_26_gram94_run0_eq

private def box12112_26_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram94_run0 0 0 2 3 (38332604224448) false).map Grid.toRows)
private def box12112_26_gram94_left : Option (Grid 12) := box12112_26_gram94_leftRows.map Grid.ofRows
private theorem box12112_26_gram94_left_eq : splitChild? row12112Orientation.signs box12112_26_gram94_run0 0 0 2 3 (38332604224448) false = box12112_26_gram94_left := by decide +kernel

private def box12112_26_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram94_run0 0 0 2 3 (38332604224448) true).map Grid.toRows)
private def box12112_26_gram94_right : Option (Grid 12) := box12112_26_gram94_rightRows.map Grid.ofRows
private theorem box12112_26_gram94_right_eq : splitChild? row12112Orientation.signs box12112_26_gram94_run0 0 0 2 3 (38332604224448) true = box12112_26_gram94_right := by decide +kernel

private def box12112_26_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram94_left.bind (run row12112Orientation.signs 26 0xb372403184914391907181969176b263716321636197a19481637163763261979176728375639172813271326132703260322130))).map Grid.toRows)
private def box12112_26_gram95_run0 : Option (Grid 12) := box12112_26_gram95_run0Rows.map Grid.ofRows
private theorem box12112_26_gram95_run0_eq : (box12112_26_gram94_left.bind (run row12112Orientation.signs 26 0xb372403184914391907181969176b263716321636197a19481637163763261979176728375639172813271326132703260322130)) = box12112_26_gram95_run0 := by decide +kernel

private theorem box12112_26_gram95_run : box12112_26_gram94_left.bind (run row12112Orientation.signs 26 0xb372403184914391907181969176b263716321636197a19481637163763261979176728375639172813271326132703260322130) = box12112_26_gram95_run0 :=
  box12112_26_gram95_run0_eq

private def box12112_26_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram95_run0 0 0 2 8 (-168883696213324) false).map Grid.toRows)
private def box12112_26_gram95_left : Option (Grid 12) := box12112_26_gram95_leftRows.map Grid.ofRows
private theorem box12112_26_gram95_left_eq : splitChild? row12112Orientation.signs box12112_26_gram95_run0 0 0 2 8 (-168883696213324) false = box12112_26_gram95_left := by decide +kernel

private def box12112_26_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram95_run0 0 0 2 8 (-168883696213324) true).map Grid.toRows)
private def box12112_26_gram95_right : Option (Grid 12) := box12112_26_gram95_rightRows.map Grid.ofRows
private theorem box12112_26_gram95_right_eq : splitChild? row12112Orientation.signs box12112_26_gram95_run0 0 0 2 8 (-168883696213324) true = box12112_26_gram95_right := by decide +kernel

private def box12112_26_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram95_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram96_run0 : Option (Grid 12) := box12112_26_gram96_run0Rows.map Grid.ofRows
private theorem box12112_26_gram96_run0_eq : (box12112_26_gram95_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram96_run0 := by decide +kernel

private theorem box12112_26_gram96_run : box12112_26_gram95_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram96_run0 :=
  box12112_26_gram96_run0_eq

def box12112_26_gram96 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram96_checked : box12112_26_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram95_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram96_run (by decide +kernel)

private def box12112_26_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram95_right.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532713270326481408192719071a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032))).map Grid.toRows)
private def box12112_26_gram97_run0 : Option (Grid 12) := box12112_26_gram97_run0Rows.map Grid.ofRows
private theorem box12112_26_gram97_run0_eq : (box12112_26_gram95_right.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532713270326481408192719071a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032)) = box12112_26_gram97_run0 := by decide +kernel

private def box12112_26_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram97_run0.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532))).map Grid.toRows)
private def box12112_26_gram97_run32 : Option (Grid 12) := box12112_26_gram97_run32Rows.map Grid.ofRows
private theorem box12112_26_gram97_run32_eq : (box12112_26_gram97_run0.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532)) = box12112_26_gram97_run32 := by decide +kernel

private def box12112_26_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram97_run32.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a7214321))).map Grid.toRows)
private def box12112_26_gram97_run64 : Option (Grid 12) := box12112_26_gram97_run64Rows.map Grid.ofRows
private theorem box12112_26_gram97_run64_eq : (box12112_26_gram97_run32.bind (run row12112Orientation.signs 32 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a7214321)) = box12112_26_gram97_run64 := by decide +kernel

private def box12112_26_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram97_run64.bind (run row12112Orientation.signs 16 0x9174916464a37483a653a64374a243a2a372a342a732a6327432643271324321))).map Grid.toRows)
private def box12112_26_gram97_run96 : Option (Grid 12) := box12112_26_gram97_run96Rows.map Grid.ofRows
private theorem box12112_26_gram97_run96_eq : (box12112_26_gram97_run64.bind (run row12112Orientation.signs 16 0x9174916464a37483a653a64374a243a2a372a342a732a6327432643271324321)) = box12112_26_gram97_run96 := by decide +kernel

private theorem box12112_26_gram97_run : box12112_26_gram95_right.bind (run row12112Orientation.signs 112 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532713270326481408192719071a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032) = box12112_26_gram97_run96 :=
  run_from_eq row12112Orientation.signs 32 80 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532713270326481408192719071a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032 box12112_26_gram97_run0_eq (run_from_eq row12112Orientation.signs 32 48 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532 box12112_26_gram97_run32_eq (run_from_eq row12112Orientation.signs 32 16 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a7214321 box12112_26_gram97_run64_eq (box12112_26_gram97_run96_eq)))

def box12112_26_gram97 : Tree 12 := .close 112 0x9174916464a37483a653a64374a243a2a372a342a732a632743264327132432142a342632163a253a372a342a72143214263a25364324231a32143214398a3b761979365a194a984978342632163a2539582a17264329271a3414231a721432184904280439861979176728593659065a194978342632163a2539582a17264814081927190714361a3416031a721432184904398a3b7429681969176a1727532713270326481408192719071a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032
private theorem box12112_26_gram97_checked : box12112_26_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram95_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram97_run (by decide +kernel)

def box12112_26_gram95 : Tree 12 := .split 26 0xb372403184914391907181969176b263716321636197a19481637163763261979176728375639172813271326132703260322130 2 8 (-168883696213324) box12112_26_gram96 box12112_26_gram97
private theorem box12112_26_gram95_checked : box12112_26_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram94_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram95_run box12112_26_gram95_left_eq box12112_26_gram95_right_eq box12112_26_gram96_checked box12112_26_gram97_checked

private def box12112_26_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram94_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram98_run0 : Option (Grid 12) := box12112_26_gram98_run0Rows.map Grid.ofRows
private theorem box12112_26_gram98_run0_eq : (box12112_26_gram94_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram98_run0 := by decide +kernel

private theorem box12112_26_gram98_run : box12112_26_gram94_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram98_run0 :=
  box12112_26_gram98_run0_eq

def box12112_26_gram98 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram98_checked : box12112_26_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram94_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram98_run (by decide +kernel)

def box12112_26_gram94 : Tree 12 := .split 1 0x8673 2 3 (38332604224448) box12112_26_gram95 box12112_26_gram98
private theorem box12112_26_gram94_checked : box12112_26_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram94_run box12112_26_gram94_left_eq box12112_26_gram94_right_eq box12112_26_gram95_checked box12112_26_gram98_checked

def box12112_26_gram90 : Tree 12 := .split 7 0x90319365958291729286a2859285 3 6 (-38851725637556) box12112_26_gram91 box12112_26_gram94
private theorem box12112_26_gram90_checked : box12112_26_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram90_run box12112_26_gram90_left_eq box12112_26_gram90_right_eq box12112_26_gram91_checked box12112_26_gram94_checked

def box12112_26_gram88 : Tree 12 := .split 3 0x728365322130 2 8 (-176767175693533) box12112_26_gram89 box12112_26_gram90
private theorem box12112_26_gram88_checked : box12112_26_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram88_run box12112_26_gram88_left_eq box12112_26_gram88_right_eq box12112_26_gram89_checked box12112_26_gram90_checked

private def box12112_26_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram87_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram99_run0 : Option (Grid 12) := box12112_26_gram99_run0Rows.map Grid.ofRows
private theorem box12112_26_gram99_run0_eq : (box12112_26_gram87_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram99_run0 := by decide +kernel

private theorem box12112_26_gram99_run : box12112_26_gram87_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram99_run0 :=
  box12112_26_gram99_run0_eq

def box12112_26_gram99 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram99_checked : box12112_26_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram87_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram99_run (by decide +kernel)

def box12112_26_gram87 : Tree 12 := .split 4 0x6172768372636130 2 3 (48982916346569) box12112_26_gram88 box12112_26_gram99
private theorem box12112_26_gram87_checked : box12112_26_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram85_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram87_run box12112_26_gram87_left_eq box12112_26_gram87_right_eq box12112_26_gram88_checked box12112_26_gram99_checked

def box12112_26_gram85 : Tree 12 := .split 3 0x213072838632 3 6 (-50643487233730) box12112_26_gram86 box12112_26_gram87
theorem box12112_26_gram85_checked : box12112_26_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram84_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram85_run box12112_26_gram85_left_eq box12112_26_gram85_right_eq box12112_26_gram86_checked box12112_26_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
