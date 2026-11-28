module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram76_left.bind (run row12112Orientation.signs 3 0x213072838632))).map Grid.toRows)
private def box12112_27_gram77_run0 : Option (Grid 12) := box12112_27_gram77_run0Rows.map Grid.ofRows
private theorem box12112_27_gram77_run0_eq : (box12112_27_gram76_left.bind (run row12112Orientation.signs 3 0x213072838632)) = box12112_27_gram77_run0 := by decide +kernel

private theorem box12112_27_gram77_run : box12112_27_gram76_left.bind (run row12112Orientation.signs 3 0x213072838632) = box12112_27_gram77_run0 :=
  box12112_27_gram77_run0_eq

private def box12112_27_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram77_run0 0 0 3 6 (-50130100256815) false).map Grid.toRows)
private def box12112_27_gram77_left : Option (Grid 12) := box12112_27_gram77_leftRows.map Grid.ofRows
private theorem box12112_27_gram77_left_eq : splitChild? row12112Orientation.signs box12112_27_gram77_run0 0 0 3 6 (-50130100256815) false = box12112_27_gram77_left := by decide +kernel

private def box12112_27_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram77_run0 0 0 3 6 (-50130100256815) true).map Grid.toRows)
private def box12112_27_gram77_right : Option (Grid 12) := box12112_27_gram77_rightRows.map Grid.ofRows
private theorem box12112_27_gram77_right_eq : splitChild? row12112Orientation.signs box12112_27_gram77_run0 0 0 3 6 (-50130100256815) true = box12112_27_gram77_right := by decide +kernel

private def box12112_27_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram77_left.bind (run row12112Orientation.signs 32 0x6321213061973296917697839263936276327132927121303210729892637263716321639172613221303210639876838673216321306398619732879172617293626130729821979276928576838673827372638632))).map Grid.toRows)
private def box12112_27_gram78_run0 : Option (Grid 12) := box12112_27_gram78_run0Rows.map Grid.ofRows
private theorem box12112_27_gram78_run0_eq : (box12112_27_gram77_left.bind (run row12112Orientation.signs 32 0x6321213061973296917697839263936276327132927121303210729892637263716321639172613221303210639876838673216321306398619732879172617293626130729821979276928576838673827372638632)) = box12112_27_gram78_run0 := by decide +kernel

private def box12112_27_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram78_run0.bind (run row12112Orientation.signs 11 0x63212130619732969176978392639362763271329271))).map Grid.toRows)
private def box12112_27_gram78_run32 : Option (Grid 12) := box12112_27_gram78_run32Rows.map Grid.ofRows
private theorem box12112_27_gram78_run32_eq : (box12112_27_gram78_run0.bind (run row12112Orientation.signs 11 0x63212130619732969176978392639362763271329271)) = box12112_27_gram78_run32 := by decide +kernel

private theorem box12112_27_gram78_run : box12112_27_gram77_left.bind (run row12112Orientation.signs 43 0x6321213061973296917697839263936276327132927121303210729892637263716321639172613221303210639876838673216321306398619732879172617293626130729821979276928576838673827372638632) = box12112_27_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6321213061973296917697839263936276327132927121303210729892637263716321639172613221303210639876838673216321306398619732879172617293626130729821979276928576838673827372638632 box12112_27_gram78_run0_eq (box12112_27_gram78_run32_eq)

def box12112_27_gram78 : Tree 12 := .close 43 0x6321213061973296917697839263936276327132927121303210729892637263716321639172613221303210639876838673216321306398619732879172617293626130729821979276928576838673827372638632
private theorem box12112_27_gram78_checked : box12112_27_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram78_run (by decide +kernel)

private def box12112_27_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_27_gram79_run0 : Option (Grid 12) := box12112_27_gram79_run0Rows.map Grid.ofRows
private theorem box12112_27_gram79_run0_eq : (box12112_27_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_27_gram79_run0 := by decide +kernel

private theorem box12112_27_gram79_run : box12112_27_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_27_gram79_run0 :=
  box12112_27_gram79_run0_eq

private def box12112_27_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram79_run0 0 0 2 3 (49344068192713) false).map Grid.toRows)
private def box12112_27_gram79_left : Option (Grid 12) := box12112_27_gram79_leftRows.map Grid.ofRows
private theorem box12112_27_gram79_left_eq : splitChild? row12112Orientation.signs box12112_27_gram79_run0 0 0 2 3 (49344068192713) false = box12112_27_gram79_left := by decide +kernel

private def box12112_27_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram79_run0 0 0 2 3 (49344068192713) true).map Grid.toRows)
private def box12112_27_gram79_right : Option (Grid 12) := box12112_27_gram79_rightRows.map Grid.ofRows
private theorem box12112_27_gram79_right_eq : splitChild? row12112Orientation.signs box12112_27_gram79_run0 0 0 2 3 (49344068192713) true = box12112_27_gram79_right := by decide +kernel

private def box12112_27_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram79_left.bind (run row12112Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12112_27_gram80_run0 : Option (Grid 12) := box12112_27_gram80_run0Rows.map Grid.ofRows
private theorem box12112_27_gram80_run0_eq : (box12112_27_gram79_left.bind (run row12112Orientation.signs 2 0x65322130)) = box12112_27_gram80_run0 := by decide +kernel

private theorem box12112_27_gram80_run : box12112_27_gram79_left.bind (run row12112Orientation.signs 2 0x65322130) = box12112_27_gram80_run0 :=
  box12112_27_gram80_run0_eq

private def box12112_27_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram80_run0 0 0 2 8 (-176074010297866) false).map Grid.toRows)
private def box12112_27_gram80_left : Option (Grid 12) := box12112_27_gram80_leftRows.map Grid.ofRows
private theorem box12112_27_gram80_left_eq : splitChild? row12112Orientation.signs box12112_27_gram80_run0 0 0 2 8 (-176074010297866) false = box12112_27_gram80_left := by decide +kernel

private def box12112_27_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram80_run0 0 0 2 8 (-176074010297866) true).map Grid.toRows)
private def box12112_27_gram80_right : Option (Grid 12) := box12112_27_gram80_rightRows.map Grid.ofRows
private theorem box12112_27_gram80_right_eq : splitChild? row12112Orientation.signs box12112_27_gram80_run0 0 0 2 8 (-176074010297866) true = box12112_27_gram80_right := by decide +kernel

private def box12112_27_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram80_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram81_run0 : Option (Grid 12) := box12112_27_gram81_run0Rows.map Grid.ofRows
private theorem box12112_27_gram81_run0_eq : (box12112_27_gram80_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram81_run0 := by decide +kernel

private theorem box12112_27_gram81_run : box12112_27_gram80_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram81_run0 :=
  box12112_27_gram81_run0_eq

def box12112_27_gram81 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram81_checked : box12112_27_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram81_run (by decide +kernel)

private def box12112_27_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram80_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285))).map Grid.toRows)
private def box12112_27_gram82_run0 : Option (Grid 12) := box12112_27_gram82_run0Rows.map Grid.ofRows
private theorem box12112_27_gram82_run0_eq : (box12112_27_gram80_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285)) = box12112_27_gram82_run0 := by decide +kernel

private theorem box12112_27_gram82_run : box12112_27_gram80_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285) = box12112_27_gram82_run0 :=
  box12112_27_gram82_run0_eq

private def box12112_27_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram82_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram82_left : Option (Grid 12) := box12112_27_gram82_leftRows.map Grid.ofRows
private theorem box12112_27_gram82_left_eq : splitChild? row12112Orientation.signs box12112_27_gram82_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram82_left := by decide +kernel

private def box12112_27_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram82_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram82_right : Option (Grid 12) := box12112_27_gram82_rightRows.map Grid.ofRows
private theorem box12112_27_gram82_right_eq : splitChild? row12112Orientation.signs box12112_27_gram82_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram82_right := by decide +kernel

private def box12112_27_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram82_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632))).map Grid.toRows)
private def box12112_27_gram83_run0 : Option (Grid 12) := box12112_27_gram83_run0Rows.map Grid.ofRows
private theorem box12112_27_gram83_run0_eq : (box12112_27_gram82_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632)) = box12112_27_gram83_run0 := by decide +kernel

private theorem box12112_27_gram83_run : box12112_27_gram82_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632) = box12112_27_gram83_run0 :=
  box12112_27_gram83_run0_eq

private def box12112_27_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram83_run0 0 0 2 3 (38787076465458) false).map Grid.toRows)
private def box12112_27_gram83_left : Option (Grid 12) := box12112_27_gram83_leftRows.map Grid.ofRows
private theorem box12112_27_gram83_left_eq : splitChild? row12112Orientation.signs box12112_27_gram83_run0 0 0 2 3 (38787076465458) false = box12112_27_gram83_left := by decide +kernel

private def box12112_27_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram83_run0 0 0 2 3 (38787076465458) true).map Grid.toRows)
private def box12112_27_gram83_right : Option (Grid 12) := box12112_27_gram83_rightRows.map Grid.ofRows
private theorem box12112_27_gram83_right_eq : splitChild? row12112Orientation.signs box12112_27_gram83_run0 0 0 2 3 (38787076465458) true = box12112_27_gram83_right := by decide +kernel

private def box12112_27_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram83_left.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a72161978196b376b276917693659783b26371632163b372b862763265327032849143916197917693657283b26381639582538265328132713261328032603292712130))).map Grid.toRows)
private def box12112_27_gram84_run0 : Option (Grid 12) := box12112_27_gram84_run0Rows.map Grid.ofRows
private theorem box12112_27_gram84_run0_eq : (box12112_27_gram83_left.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a72161978196b376b276917693659783b26371632163b372b862763265327032849143916197917693657283b26381639582538265328132713261328032603292712130)) = box12112_27_gram84_run0 := by decide +kernel

private def box12112_27_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram84_run0.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a7216197))).map Grid.toRows)
private def box12112_27_gram84_run32 : Option (Grid 12) := box12112_27_gram84_run32Rows.map Grid.ofRows
private theorem box12112_27_gram84_run32_eq : (box12112_27_gram84_run0.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a7216197)) = box12112_27_gram84_run32 := by decide +kernel

private def box12112_27_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram84_run32.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a72184904398619790769783916371632163))).map Grid.toRows)
private def box12112_27_gram84_run64 : Option (Grid 12) := box12112_27_gram84_run64Rows.map Grid.ofRows
private theorem box12112_27_gram84_run64_eq : (box12112_27_gram84_run32.bind (run row12112Orientation.signs 32 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a72184904398619790769783916371632163)) = box12112_27_gram84_run64 := by decide +kernel

private def box12112_27_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram84_run64.bind (run row12112Orientation.signs 14 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263))).map Grid.toRows)
private def box12112_27_gram84_run96 : Option (Grid 12) := box12112_27_gram84_run96Rows.map Grid.ofRows
private theorem box12112_27_gram84_run96_eq : (box12112_27_gram84_run64.bind (run row12112Orientation.signs 14 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263)) = box12112_27_gram84_run96 := by decide +kernel

private theorem box12112_27_gram84_run : box12112_27_gram83_left.bind (run row12112Orientation.signs 110 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a72161978196b376b276917693659783b26371632163b372b862763265327032849143916197917693657283b26381639582538265328132713261328032603292712130) = box12112_27_gram84_run96 :=
  run_from_eq row12112Orientation.signs 32 78 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a72161978196b376b276917693659783b26371632163b372b862763265327032849143916197917693657283b26381639582538265328132713261328032603292712130 box12112_27_gram84_run0_eq (run_from_eq row12112Orientation.signs 32 46 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a7216197 box12112_27_gram84_run32_eq (run_from_eq row12112Orientation.signs 32 14 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a72184904398619790769783916371632163 box12112_27_gram84_run64_eq (box12112_27_gram84_run96_eq)))

def box12112_27_gram84 : Tree 12 := .close 110 0xa7427432a2714271a72174baa1b772a4b1a4a274a16442a374834263a16371632163a653a253a372a632b13264714361a721a32174ba6498b1a4a194a984b4837483a253a1724361a341a721849043986197907697839163716321637063a253a132408190714361a3416031849064804398a3b7619742968196907693659783216370639582b372a1728132713284914081927190714361a72161978196b376b276917693659783b26371632163b372b862763265327032849143916197917693657283b26381639582538265328132713261328032603292712130
private theorem box12112_27_gram84_checked : box12112_27_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram84_run (by decide +kernel)

private def box12112_27_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram83_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram85_run0 : Option (Grid 12) := box12112_27_gram85_run0Rows.map Grid.ofRows
private theorem box12112_27_gram85_run0_eq : (box12112_27_gram83_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram85_run0 := by decide +kernel

private theorem box12112_27_gram85_run : box12112_27_gram83_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram85_run0 :=
  box12112_27_gram85_run0_eq

def box12112_27_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram85_checked : box12112_27_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram85_run (by decide +kernel)

def box12112_27_gram83 : Tree 12 := .split 7 0xa194917292867683867372638632 2 3 (38787076465458) box12112_27_gram84 box12112_27_gram85
private theorem box12112_27_gram83_checked : box12112_27_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram83_run box12112_27_gram83_left_eq box12112_27_gram83_right_eq box12112_27_gram84_checked box12112_27_gram85_checked

private def box12112_27_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram82_right.bind (run row12112Orientation.signs 2 0x76838673))).map Grid.toRows)
private def box12112_27_gram86_run0 : Option (Grid 12) := box12112_27_gram86_run0Rows.map Grid.ofRows
private theorem box12112_27_gram86_run0_eq : (box12112_27_gram82_right.bind (run row12112Orientation.signs 2 0x76838673)) = box12112_27_gram86_run0 := by decide +kernel

private theorem box12112_27_gram86_run : box12112_27_gram82_right.bind (run row12112Orientation.signs 2 0x76838673) = box12112_27_gram86_run0 :=
  box12112_27_gram86_run0_eq

private def box12112_27_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram86_run0 0 0 2 3 (38787076465458) false).map Grid.toRows)
private def box12112_27_gram86_left : Option (Grid 12) := box12112_27_gram86_leftRows.map Grid.ofRows
private theorem box12112_27_gram86_left_eq : splitChild? row12112Orientation.signs box12112_27_gram86_run0 0 0 2 3 (38787076465458) false = box12112_27_gram86_left := by decide +kernel

private def box12112_27_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram86_run0 0 0 2 3 (38787076465458) true).map Grid.toRows)
private def box12112_27_gram86_right : Option (Grid 12) := box12112_27_gram86_rightRows.map Grid.ofRows
private theorem box12112_27_gram86_right_eq : splitChild? row12112Orientation.signs box12112_27_gram86_run0 0 0 2 3 (38787076465458) true = box12112_27_gram86_right := by decide +kernel

private def box12112_27_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram86_left.bind (run row12112Orientation.signs 27 0x4031b3728491439190718196917671632163813270326197b37691768163716321637632619791767283756350626532613260322130))).map Grid.toRows)
private def box12112_27_gram87_run0 : Option (Grid 12) := box12112_27_gram87_run0Rows.map Grid.ofRows
private theorem box12112_27_gram87_run0_eq : (box12112_27_gram86_left.bind (run row12112Orientation.signs 27 0x4031b3728491439190718196917671632163813270326197b37691768163716321637632619791767283756350626532613260322130)) = box12112_27_gram87_run0 := by decide +kernel

private theorem box12112_27_gram87_run : box12112_27_gram86_left.bind (run row12112Orientation.signs 27 0x4031b3728491439190718196917671632163813270326197b37691768163716321637632619791767283756350626532613260322130) = box12112_27_gram87_run0 :=
  box12112_27_gram87_run0_eq

private def box12112_27_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram87_run0 0 0 2 8 (-168363452805356) false).map Grid.toRows)
private def box12112_27_gram87_left : Option (Grid 12) := box12112_27_gram87_leftRows.map Grid.ofRows
private theorem box12112_27_gram87_left_eq : splitChild? row12112Orientation.signs box12112_27_gram87_run0 0 0 2 8 (-168363452805356) false = box12112_27_gram87_left := by decide +kernel

private def box12112_27_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram87_run0 0 0 2 8 (-168363452805356) true).map Grid.toRows)
private def box12112_27_gram87_right : Option (Grid 12) := box12112_27_gram87_rightRows.map Grid.ofRows
private theorem box12112_27_gram87_right_eq : splitChild? row12112Orientation.signs box12112_27_gram87_run0 0 0 2 8 (-168363452805356) true = box12112_27_gram87_right := by decide +kernel

private def box12112_27_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram87_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram88_run0 : Option (Grid 12) := box12112_27_gram88_run0Rows.map Grid.ofRows
private theorem box12112_27_gram88_run0_eq : (box12112_27_gram87_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram88_run0 := by decide +kernel

private theorem box12112_27_gram88_run : box12112_27_gram87_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram88_run0 :=
  box12112_27_gram88_run0_eq

def box12112_27_gram88 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram88_checked : box12112_27_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram88_run (by decide +kernel)

private def box12112_27_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram87_right.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a2857285936590659783216395827532713270326481408192719071603184906197917672859365906595827532653271327032408192719286728575825382508281328032))).map Grid.toRows)
private def box12112_27_gram89_run0 : Option (Grid 12) := box12112_27_gram89_run0Rows.map Grid.ofRows
private theorem box12112_27_gram89_run0_eq : (box12112_27_gram87_right.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a2857285936590659783216395827532713270326481408192719071603184906197917672859365906595827532653271327032408192719286728575825382508281328032)) = box12112_27_gram89_run0 := by decide +kernel

private def box12112_27_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram89_run0.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a28572859365))).map Grid.toRows)
private def box12112_27_gram89_run32 : Option (Grid 12) := box12112_27_gram89_run32Rows.map Grid.ofRows
private theorem box12112_27_gram89_run32_eq : (box12112_27_gram89_run0.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a28572859365)) = box12112_27_gram89_run32 := by decide +kernel

private def box12112_27_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram89_run32.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a7214321849064804280))).map Grid.toRows)
private def box12112_27_gram89_run64 : Option (Grid 12) := box12112_27_gram89_run64Rows.map Grid.ofRows
private theorem box12112_27_gram89_run64_eq : (box12112_27_gram89_run32.bind (run row12112Orientation.signs 32 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a7214321849064804280)) = box12112_27_gram89_run64 := by decide +kernel

private def box12112_27_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram89_run64.bind (run row12112Orientation.signs 14 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321))).map Grid.toRows)
private def box12112_27_gram89_run96 : Option (Grid 12) := box12112_27_gram89_run96Rows.map Grid.ofRows
private theorem box12112_27_gram89_run96_eq : (box12112_27_gram89_run64.bind (run row12112Orientation.signs 14 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321)) = box12112_27_gram89_run96 := by decide +kernel

private theorem box12112_27_gram89_run : box12112_27_gram87_right.bind (run row12112Orientation.signs 110 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a2857285936590659783216395827532713270326481408192719071603184906197917672859365906595827532653271327032408192719286728575825382508281328032) = box12112_27_gram89_run96 :=
  run_from_eq row12112Orientation.signs 32 78 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a2857285936590659783216395827532713270326481408192719071603184906197917672859365906595827532653271327032408192719286728575825382508281328032 box12112_27_gram89_run0_eq (run_from_eq row12112Orientation.signs 32 46 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a28572859365 box12112_27_gram89_run32_eq (run_from_eq row12112Orientation.signs 32 14 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a7214321849064804280 box12112_27_gram89_run64_eq (box12112_27_gram89_run96_eq)))

def box12112_27_gram89 : Tree 12 := .close 110 0x6194917464a374a2a372a73242a3a653a253a372a342a253a3214321a194a98442632163a253a172a3414231a721432184904398a3b761979065a194a98497834263a2539582a1727132408192719071a341a721432184906480428043988196917693659065a194a98497837483426321639582a17281327132648140819271907143616031432184904398a3b76197429681969176a2857285936590659783216395827532713270326481408192719071603184906197917672859365906595827532653271327032408192719286728575825382508281328032
private theorem box12112_27_gram89_checked : box12112_27_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram87_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram89_run (by decide +kernel)

def box12112_27_gram87 : Tree 12 := .split 27 0x4031b3728491439190718196917671632163813270326197b37691768163716321637632619791767283756350626532613260322130 2 8 (-168363452805356) box12112_27_gram88 box12112_27_gram89
private theorem box12112_27_gram87_checked : box12112_27_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram87_run box12112_27_gram87_left_eq box12112_27_gram87_right_eq box12112_27_gram88_checked box12112_27_gram89_checked

private def box12112_27_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram86_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram90_run0 : Option (Grid 12) := box12112_27_gram90_run0Rows.map Grid.ofRows
private theorem box12112_27_gram90_run0_eq : (box12112_27_gram86_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram90_run0 := by decide +kernel

private theorem box12112_27_gram90_run : box12112_27_gram86_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram90_run0 :=
  box12112_27_gram90_run0_eq

def box12112_27_gram90 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram90_checked : box12112_27_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram90_run (by decide +kernel)

def box12112_27_gram86 : Tree 12 := .split 2 0x76838673 2 3 (38787076465458) box12112_27_gram87 box12112_27_gram90
private theorem box12112_27_gram86_checked : box12112_27_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram86_run box12112_27_gram86_left_eq box12112_27_gram86_right_eq box12112_27_gram87_checked box12112_27_gram90_checked

def box12112_27_gram82 : Tree 12 := .split 7 0x90319365958291729286a2859285 3 6 (-38353278161707) box12112_27_gram83 box12112_27_gram86
private theorem box12112_27_gram82_checked : box12112_27_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram82_run box12112_27_gram82_left_eq box12112_27_gram82_right_eq box12112_27_gram83_checked box12112_27_gram86_checked

def box12112_27_gram80 : Tree 12 := .split 2 0x65322130 2 8 (-176074010297866) box12112_27_gram81 box12112_27_gram82
private theorem box12112_27_gram80_checked : box12112_27_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram80_run box12112_27_gram80_left_eq box12112_27_gram80_right_eq box12112_27_gram81_checked box12112_27_gram82_checked

private def box12112_27_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram79_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram91_run0 : Option (Grid 12) := box12112_27_gram91_run0Rows.map Grid.ofRows
private theorem box12112_27_gram91_run0_eq : (box12112_27_gram79_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram91_run0 := by decide +kernel

private theorem box12112_27_gram91_run : box12112_27_gram79_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram91_run0 :=
  box12112_27_gram91_run0_eq

def box12112_27_gram91 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram91_checked : box12112_27_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram91_run (by decide +kernel)

def box12112_27_gram79 : Tree 12 := .split 4 0x6172768372636130 2 3 (49344068192713) box12112_27_gram80 box12112_27_gram91
private theorem box12112_27_gram79_checked : box12112_27_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram79_run box12112_27_gram79_left_eq box12112_27_gram79_right_eq box12112_27_gram80_checked box12112_27_gram91_checked

def box12112_27_gram77 : Tree 12 := .split 3 0x213072838632 3 6 (-50130100256815) box12112_27_gram78 box12112_27_gram79
theorem box12112_27_gram77_checked : box12112_27_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram77_run box12112_27_gram77_left_eq box12112_27_gram77_right_eq box12112_27_gram78_checked box12112_27_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
