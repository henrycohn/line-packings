module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_21_gram167_run : box12112_21_gram166_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram166_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram166_left

private def box12112_21_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram166_left 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram167_left : Option (Grid 12) := box12112_21_gram167_leftRows.map Grid.ofRows
private theorem box12112_21_gram167_left_eq : splitChild? row12112Orientation.signs box12112_21_gram166_left 0 0 2 8 (-184989043624473) false = box12112_21_gram167_left := by decide +kernel

private def box12112_21_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram166_left 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram167_right : Option (Grid 12) := box12112_21_gram167_rightRows.map Grid.ofRows
private theorem box12112_21_gram167_right_eq : splitChild? row12112Orientation.signs box12112_21_gram166_left 0 0 2 8 (-184989043624473) true = box12112_21_gram167_right := by decide +kernel

private def box12112_21_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram167_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram168_run0 : Option (Grid 12) := box12112_21_gram168_run0Rows.map Grid.ofRows
private theorem box12112_21_gram168_run0_eq : (box12112_21_gram167_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram168_run0 := by decide +kernel

private theorem box12112_21_gram168_run : box12112_21_gram167_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram168_run0 :=
  box12112_21_gram168_run0_eq

def box12112_21_gram168 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram168_checked : box12112_21_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram168_run (by decide +kernel)

private theorem box12112_21_gram169_run : box12112_21_gram167_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram167_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram167_right

private def box12112_21_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram167_right 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram169_left : Option (Grid 12) := box12112_21_gram169_leftRows.map Grid.ofRows
private theorem box12112_21_gram169_left_eq : splitChild? row12112Orientation.signs box12112_21_gram167_right 0 0 2 3 (47548255356798) false = box12112_21_gram169_left := by decide +kernel

private def box12112_21_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram167_right 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram169_right : Option (Grid 12) := box12112_21_gram169_rightRows.map Grid.ofRows
private theorem box12112_21_gram169_right_eq : splitChild? row12112Orientation.signs box12112_21_gram167_right 0 0 2 3 (47548255356798) true = box12112_21_gram169_right := by decide +kernel

private theorem box12112_21_gram170_run : box12112_21_gram169_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram169_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram169_left

private def box12112_21_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram169_left 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram170_left : Option (Grid 12) := box12112_21_gram170_leftRows.map Grid.ofRows
private theorem box12112_21_gram170_left_eq : splitChild? row12112Orientation.signs box12112_21_gram169_left 0 0 3 6 (-17591877666999) false = box12112_21_gram170_left := by decide +kernel

private def box12112_21_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram169_left 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram170_right : Option (Grid 12) := box12112_21_gram170_rightRows.map Grid.ofRows
private theorem box12112_21_gram170_right_eq : splitChild? row12112Orientation.signs box12112_21_gram169_left 0 0 3 6 (-17591877666999) true = box12112_21_gram170_right := by decide +kernel

private def box12112_21_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram170_left.bind (run row12112Orientation.signs 5 0x75637683867386326532))).map Grid.toRows)
private def box12112_21_gram171_run0 : Option (Grid 12) := box12112_21_gram171_run0Rows.map Grid.ofRows
private theorem box12112_21_gram171_run0_eq : (box12112_21_gram170_left.bind (run row12112Orientation.signs 5 0x75637683867386326532)) = box12112_21_gram171_run0 := by decide +kernel

private theorem box12112_21_gram171_run : box12112_21_gram170_left.bind (run row12112Orientation.signs 5 0x75637683867386326532) = box12112_21_gram171_run0 :=
  box12112_21_gram171_run0_eq

private def box12112_21_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram171_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram171_left : Option (Grid 12) := box12112_21_gram171_leftRows.map Grid.ofRows
private theorem box12112_21_gram171_left_eq : splitChild? row12112Orientation.signs box12112_21_gram171_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram171_left := by decide +kernel

private def box12112_21_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram171_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram171_right : Option (Grid 12) := box12112_21_gram171_rightRows.map Grid.ofRows
private theorem box12112_21_gram171_right_eq : splitChild? row12112Orientation.signs box12112_21_gram171_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram171_right := by decide +kernel

private def box12112_21_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram171_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram172_run0 : Option (Grid 12) := box12112_21_gram172_run0Rows.map Grid.ofRows
private theorem box12112_21_gram172_run0_eq : (box12112_21_gram171_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram172_run0 := by decide +kernel

private theorem box12112_21_gram172_run : box12112_21_gram171_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram172_run0 :=
  box12112_21_gram172_run0_eq

def box12112_21_gram172 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram172_checked : box12112_21_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram172_run (by decide +kernel)

private def box12112_21_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram171_right.bind (run row12112Orientation.signs 3 0x9286a2857285))).map Grid.toRows)
private def box12112_21_gram173_run0 : Option (Grid 12) := box12112_21_gram173_run0Rows.map Grid.ofRows
private theorem box12112_21_gram173_run0_eq : (box12112_21_gram171_right.bind (run row12112Orientation.signs 3 0x9286a2857285)) = box12112_21_gram173_run0 := by decide +kernel

private theorem box12112_21_gram173_run : box12112_21_gram171_right.bind (run row12112Orientation.signs 3 0x9286a2857285) = box12112_21_gram173_run0 :=
  box12112_21_gram173_run0_eq

private def box12112_21_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram173_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram173_left : Option (Grid 12) := box12112_21_gram173_leftRows.map Grid.ofRows
private theorem box12112_21_gram173_left_eq : splitChild? row12112Orientation.signs box12112_21_gram173_run0 0 0 2 3 (36249428774579) false = box12112_21_gram173_left := by decide +kernel

private def box12112_21_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram173_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram173_right : Option (Grid 12) := box12112_21_gram173_rightRows.map Grid.ofRows
private theorem box12112_21_gram173_right_eq : splitChild? row12112Orientation.signs box12112_21_gram173_run0 0 0 2 3 (36249428774579) true = box12112_21_gram173_right := by decide +kernel

private def box12112_21_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram173_left.bind (run row12112Orientation.signs 6 0x713272835382917251322130))).map Grid.toRows)
private def box12112_21_gram174_run0 : Option (Grid 12) := box12112_21_gram174_run0Rows.map Grid.ofRows
private theorem box12112_21_gram174_run0_eq : (box12112_21_gram173_left.bind (run row12112Orientation.signs 6 0x713272835382917251322130)) = box12112_21_gram174_run0 := by decide +kernel

private theorem box12112_21_gram174_run : box12112_21_gram173_left.bind (run row12112Orientation.signs 6 0x713272835382917251322130) = box12112_21_gram174_run0 :=
  box12112_21_gram174_run0_eq

private def box12112_21_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram174_run0 0 0 3 6 (-23524602819151) false).map Grid.toRows)
private def box12112_21_gram174_left : Option (Grid 12) := box12112_21_gram174_leftRows.map Grid.ofRows
private theorem box12112_21_gram174_left_eq : splitChild? row12112Orientation.signs box12112_21_gram174_run0 0 0 3 6 (-23524602819151) false = box12112_21_gram174_left := by decide +kernel

private def box12112_21_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram174_run0 0 0 3 6 (-23524602819151) true).map Grid.toRows)
private def box12112_21_gram174_right : Option (Grid 12) := box12112_21_gram174_rightRows.map Grid.ofRows
private theorem box12112_21_gram174_right_eq : splitChild? row12112Orientation.signs box12112_21_gram174_run0 0 0 3 6 (-23524602819151) true = box12112_21_gram174_right := by decide +kernel

private def box12112_21_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram174_left.bind (run row12112Orientation.signs 32 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163936595827132927161979065978321636197917672859365a19475639582713292716197928691767285b1657683867375635163506286327632653261326032))).map Grid.toRows)
private def box12112_21_gram175_run0 : Option (Grid 12) := box12112_21_gram175_run0Rows.map Grid.ofRows
private theorem box12112_21_gram175_run0_eq : (box12112_21_gram174_left.bind (run row12112Orientation.signs 32 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163936595827132927161979065978321636197917672859365a19475639582713292716197928691767285b1657683867375635163506286327632653261326032)) = box12112_21_gram175_run0 := by decide +kernel

private def box12112_21_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram175_run0.bind (run row12112Orientation.signs 21 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163))).map Grid.toRows)
private def box12112_21_gram175_run32 : Option (Grid 12) := box12112_21_gram175_run32Rows.map Grid.ofRows
private theorem box12112_21_gram175_run32_eq : (box12112_21_gram175_run0.bind (run row12112Orientation.signs 21 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163)) = box12112_21_gram175_run32 := by decide +kernel

private theorem box12112_21_gram175_run : box12112_21_gram174_left.bind (run row12112Orientation.signs 53 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163936595827132927161979065978321636197917672859365a19475639582713292716197928691767285b1657683867375635163506286327632653261326032) = box12112_21_gram175_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163936595827132927161979065978321636197917672859365a19475639582713292716197928691767285b1657683867375635163506286327632653261326032 box12112_21_gram175_run0_eq (box12112_21_gram175_run32_eq)

private def box12112_21_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram175_run32 0 0 2 8 (-167842067756747) false).map Grid.toRows)
private def box12112_21_gram175_left : Option (Grid 12) := box12112_21_gram175_leftRows.map Grid.ofRows
private theorem box12112_21_gram175_left_eq : splitChild? row12112Orientation.signs box12112_21_gram175_run32 0 0 2 8 (-167842067756747) false = box12112_21_gram175_left := by decide +kernel

private def box12112_21_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram175_run32 0 0 2 8 (-167842067756747) true).map Grid.toRows)
private def box12112_21_gram175_right : Option (Grid 12) := box12112_21_gram175_rightRows.map Grid.ofRows
private theorem box12112_21_gram175_right_eq : splitChild? row12112Orientation.signs box12112_21_gram175_run32 0 0 2 8 (-167842067756747) true = box12112_21_gram175_right := by decide +kernel

private def box12112_21_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram175_left.bind (run row12112Orientation.signs 32 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a6539582b372a17276326532b1327132849143914051619781969286b376b2769176a2857285a8759365768375837283516395826582a3825382508286328132a721))).map Grid.toRows)
private def box12112_21_gram176_run0 : Option (Grid 12) := box12112_21_gram176_run0Rows.map Grid.ofRows
private theorem box12112_21_gram176_run0_eq : (box12112_21_gram175_left.bind (run row12112Orientation.signs 32 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a6539582b372a17276326532b1327132849143914051619781969286b376b2769176a2857285a8759365768375837283516395826582a3825382508286328132a721)) = box12112_21_gram176_run0 := by decide +kernel

private def box12112_21_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram176_run0.bind (run row12112Orientation.signs 32 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a653))).map Grid.toRows)
private def box12112_21_gram176_run32 : Option (Grid 12) := box12112_21_gram176_run32Rows.map Grid.ofRows
private theorem box12112_21_gram176_run32_eq : (box12112_21_gram176_run0.bind (run row12112Orientation.signs 32 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a653)) = box12112_21_gram176_run32 := by decide +kernel

private def box12112_21_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram176_run32.bind (run row12112Orientation.signs 18 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163))).map Grid.toRows)
private def box12112_21_gram176_run64 : Option (Grid 12) := box12112_21_gram176_run64Rows.map Grid.ofRows
private theorem box12112_21_gram176_run64_eq : (box12112_21_gram176_run32.bind (run row12112Orientation.signs 18 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163)) = box12112_21_gram176_run64 := by decide +kernel

private theorem box12112_21_gram176_run : box12112_21_gram175_left.bind (run row12112Orientation.signs 82 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a6539582b372a17276326532b1327132849143914051619781969286b376b2769176a2857285a8759365768375837283516395826582a3825382508286328132a721) = box12112_21_gram176_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a6539582b372a17276326532b1327132849143914051619781969286b376b2769176a2857285a8759365768375837283516395826582a3825382508286328132a721 box12112_21_gram176_run0_eq (run_from_eq row12112Orientation.signs 32 18 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a653 box12112_21_gram176_run32_eq (box12112_21_gram176_run64_eq))

def box12112_21_gram176 : Tree 12 := .close 82 0xa152a1425142a251a2412130321054baa1b7b1a4a194a964b5634263b163716351632163a653b372a372a172b4326481a3614361a651a251a34164314231a72143218490428043984298a3b761978196b3769365906597838673b263716351632163a6539582b372a17276326532b1327132849143914051619781969286b376b2769176a2857285a8759365768375837283516395826582a3825382508286328132a721
private theorem box12112_21_gram176_checked : box12112_21_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram176_run (by decide +kernel)

private def box12112_21_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram175_right.bind (run row12112Orientation.signs 32 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398a3b742969365b563b263648140819271a7218490b37690659582a17276326532713284914081927140519286a285728575638163516353825082865280328491))).map Grid.toRows)
private def box12112_21_gram177_run0 : Option (Grid 12) := box12112_21_gram177_run0Rows.map Grid.ofRows
private theorem box12112_21_gram177_run0_eq : (box12112_21_gram175_right.bind (run row12112Orientation.signs 32 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398a3b742969365b563b263648140819271a7218490b37690659582a17276326532713284914081927140519286a285728575638163516353825082865280328491)) = box12112_21_gram177_run0 := by decide +kernel

private def box12112_21_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram177_run0.bind (run row12112Orientation.signs 32 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398))).map Grid.toRows)
private def box12112_21_gram177_run32 : Option (Grid 12) := box12112_21_gram177_run32Rows.map Grid.ofRows
private theorem box12112_21_gram177_run32_eq : (box12112_21_gram177_run0.bind (run row12112Orientation.signs 32 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398)) = box12112_21_gram177_run32 := by decide +kernel

private theorem box12112_21_gram177_run : box12112_21_gram175_right.bind (run row12112Orientation.signs 64 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398a3b742969365b563b263648140819271a7218490b37690659582a17276326532713284914081927140519286a285728575638163516353825082865280328491) = box12112_21_gram177_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398a3b742969365b563b263648140819271a7218490b37690659582a17276326532713284914081927140519286a285728575638163516353825082865280328491 box12112_21_gram177_run0_eq (box12112_21_gram177_run32_eq)

def box12112_21_gram177 : Tree 12 := .close 64 0xa27172a4a164a15464a354a342a35463a653a253a243a372a172a742a342a6327432a321432174ba54baa3b74263a253b372b4326432a3414231432142104398a3b742969365b563b263648140819271a7218490b37690659582a17276326532713284914081927140519286a285728575638163516353825082865280328491
private theorem box12112_21_gram177_checked : box12112_21_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram177_run (by decide +kernel)

def box12112_21_gram175 : Tree 12 := .split 53 0x917697838163619791769365978395827132927190719365216370639582713292716197917697832163936595827132927161979065978321636197917672859365a19475639582713292716197928691767285b1657683867375635163506286327632653261326032 2 8 (-167842067756747) box12112_21_gram176 box12112_21_gram177
private theorem box12112_21_gram175_checked : box12112_21_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram175_run box12112_21_gram175_left_eq box12112_21_gram175_right_eq box12112_21_gram176_checked box12112_21_gram177_checked

private def box12112_21_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram174_right.bind (run row12112Orientation.signs 19 0xa1948673b263a721b3769176a19476327032619791767285b165768375635163653261326032))).map Grid.toRows)
private def box12112_21_gram178_run0 : Option (Grid 12) := box12112_21_gram178_run0Rows.map Grid.ofRows
private theorem box12112_21_gram178_run0_eq : (box12112_21_gram174_right.bind (run row12112Orientation.signs 19 0xa1948673b263a721b3769176a19476327032619791767285b165768375635163653261326032)) = box12112_21_gram178_run0 := by decide +kernel

private theorem box12112_21_gram178_run : box12112_21_gram174_right.bind (run row12112Orientation.signs 19 0xa1948673b263a721b3769176a19476327032619791767285b165768375635163653261326032) = box12112_21_gram178_run0 :=
  box12112_21_gram178_run0_eq

private def box12112_21_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram178_run0 0 0 2 8 (-167842067756747) false).map Grid.toRows)
private def box12112_21_gram178_left : Option (Grid 12) := box12112_21_gram178_leftRows.map Grid.ofRows
private theorem box12112_21_gram178_left_eq : splitChild? row12112Orientation.signs box12112_21_gram178_run0 0 0 2 8 (-167842067756747) false = box12112_21_gram178_left := by decide +kernel

private def box12112_21_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram178_run0 0 0 2 8 (-167842067756747) true).map Grid.toRows)
private def box12112_21_gram178_right : Option (Grid 12) := box12112_21_gram178_rightRows.map Grid.ofRows
private theorem box12112_21_gram178_right_eq : splitChild? row12112Orientation.signs box12112_21_gram178_run0 0 0 2 8 (-167842067756747) true = box12112_21_gram178_right := by decide +kernel

private def box12112_21_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram178_left.bind (run row12112Orientation.signs 32 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582a17276326532b1327132849143914081927190714051a721619781969286b3769176a2857285a875936590657683758372838163516395825382508286328032))).map Grid.toRows)
private def box12112_21_gram179_run0 : Option (Grid 12) := box12112_21_gram179_run0Rows.map Grid.ofRows
private theorem box12112_21_gram179_run0_eq : (box12112_21_gram178_left.bind (run row12112Orientation.signs 32 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582a17276326532b1327132849143914081927190714051a721619781969286b3769176a2857285a875936590657683758372838163516395825382508286328032)) = box12112_21_gram179_run0 := by decide +kernel

private def box12112_21_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram179_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582))).map Grid.toRows)
private def box12112_21_gram179_run32 : Option (Grid 12) := box12112_21_gram179_run32Rows.map Grid.ofRows
private theorem box12112_21_gram179_run32_eq : (box12112_21_gram179_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582)) = box12112_21_gram179_run32 := by decide +kernel

private def box12112_21_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram179_run32.bind (run row12112Orientation.signs 13 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394))).map Grid.toRows)
private def box12112_21_gram179_run64 : Option (Grid 12) := box12112_21_gram179_run64Rows.map Grid.ofRows
private theorem box12112_21_gram179_run64_eq : (box12112_21_gram179_run32.bind (run row12112Orientation.signs 13 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394)) = box12112_21_gram179_run64 := by decide +kernel

private theorem box12112_21_gram179_run : box12112_21_gram178_left.bind (run row12112Orientation.signs 77 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582a17276326532b1327132849143914081927190714051a721619781969286b3769176a2857285a875936590657683758372838163516395825382508286328032) = box12112_21_gram179_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582a17276326532b1327132849143914081927190714051a721619781969286b3769176a2857285a875936590657683758372838163516395825382508286328032 box12112_21_gram179_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582 box12112_21_gram179_run32_eq (box12112_21_gram179_run64_eq))

def box12112_21_gram179 : Tree 12 := .close 77 0xa253a243a372a342a251a2414231a72143214398a1b7b1a4a394a194b483b8634263b163716351632163b372a17264814361a251a9416431a72184906480428043986197819691767285936590657563b2637163516321639582a17276326532b1327132849143914081927190714051a721619781969286b3769176a2857285a875936590657683758372838163516395825382508286328032
private theorem box12112_21_gram179_checked : box12112_21_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram179_run (by decide +kernel)

private def box12112_21_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram178_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5a2859783b563b2632163b872b3726197a8b59365b563b263b1639582b372b863b263b372b263b372b172b263b372b263b3727632653271329271728575635382))).map Grid.toRows)
private def box12112_21_gram180_run0 : Option (Grid 12) := box12112_21_gram180_run0Rows.map Grid.ofRows
private theorem box12112_21_gram180_run0_eq : (box12112_21_gram178_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5a2859783b563b2632163b872b3726197a8b59365b563b263b1639582b372b863b263b372b263b372b172b263b372b263b3727632653271329271728575635382)) = box12112_21_gram180_run0 := by decide +kernel

private def box12112_21_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram180_run0.bind (run row12112Orientation.signs 27 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5))).map Grid.toRows)
private def box12112_21_gram180_run32 : Option (Grid 12) := box12112_21_gram180_run32Rows.map Grid.ofRows
private theorem box12112_21_gram180_run32_eq : (box12112_21_gram180_run0.bind (run row12112Orientation.signs 27 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5)) = box12112_21_gram180_run32 := by decide +kernel

private theorem box12112_21_gram180_run : box12112_21_gram178_right.bind (run row12112Orientation.signs 59 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5a2859783b563b2632163b872b3726197a8b59365b563b263b1639582b372b863b263b372b263b372b172b263b372b263b3727632653271329271728575635382) = box12112_21_gram180_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5a2859783b563b2632163b872b3726197a8b59365b563b263b1639582b372b863b263b372b263b372b172b263b372b263b3727632653271329271728575635382 box12112_21_gram180_run0_eq (box12112_21_gram180_run32_eq)

def box12112_21_gram180 : Tree 12 := .close 59 0x51baa1b7b1a5b563b372a172a72151bab1a5a285b563b263b372a172713251baa8b5b1a5a285b563b26351632163b372a1726197a8b5a2859783b563b2632163b872b3726197a8b59365b563b263b1639582b372b863b263b372b263b372b172b263b372b263b3727632653271329271728575635382
private theorem box12112_21_gram180_checked : box12112_21_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram180_run (by decide +kernel)

def box12112_21_gram178 : Tree 12 := .split 19 0xa1948673b263a721b3769176a19476327032619791767285b165768375635163653261326032 2 8 (-167842067756747) box12112_21_gram179 box12112_21_gram180
private theorem box12112_21_gram178_checked : box12112_21_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram174_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram178_run box12112_21_gram178_left_eq box12112_21_gram178_right_eq box12112_21_gram179_checked box12112_21_gram180_checked

def box12112_21_gram174 : Tree 12 := .split 6 0x713272835382917251322130 3 6 (-23524602819151) box12112_21_gram175 box12112_21_gram178
private theorem box12112_21_gram174_checked : box12112_21_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram174_run box12112_21_gram174_left_eq box12112_21_gram174_right_eq box12112_21_gram175_checked box12112_21_gram178_checked

private def box12112_21_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram173_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram181_run0 : Option (Grid 12) := box12112_21_gram181_run0Rows.map Grid.ofRows
private theorem box12112_21_gram181_run0_eq : (box12112_21_gram173_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram181_run0 := by decide +kernel

private theorem box12112_21_gram181_run : box12112_21_gram173_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram181_run0 :=
  box12112_21_gram181_run0_eq

def box12112_21_gram181 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram181_checked : box12112_21_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram181_run (by decide +kernel)

def box12112_21_gram173 : Tree 12 := .split 3 0x9286a2857285 2 3 (36249428774579) box12112_21_gram174 box12112_21_gram181
private theorem box12112_21_gram173_checked : box12112_21_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram173_run box12112_21_gram173_left_eq box12112_21_gram173_right_eq box12112_21_gram174_checked box12112_21_gram181_checked

def box12112_21_gram171 : Tree 12 := .split 5 0x75637683867386326532 2 8 (-173557726379322) box12112_21_gram172 box12112_21_gram173
private theorem box12112_21_gram171_checked : box12112_21_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram171_run box12112_21_gram171_left_eq box12112_21_gram171_right_eq box12112_21_gram172_checked box12112_21_gram173_checked

private theorem box12112_21_gram182_run : box12112_21_gram170_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram170_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram170_right

private def box12112_21_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram170_right 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram182_left : Option (Grid 12) := box12112_21_gram182_leftRows.map Grid.ofRows
private theorem box12112_21_gram182_left_eq : splitChild? row12112Orientation.signs box12112_21_gram170_right 0 0 2 8 (-173557726379322) false = box12112_21_gram182_left := by decide +kernel

private def box12112_21_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram170_right 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram182_right : Option (Grid 12) := box12112_21_gram182_rightRows.map Grid.ofRows
private theorem box12112_21_gram182_right_eq : splitChild? row12112Orientation.signs box12112_21_gram170_right 0 0 2 8 (-173557726379322) true = box12112_21_gram182_right := by decide +kernel

private def box12112_21_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram182_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram183_run0 : Option (Grid 12) := box12112_21_gram183_run0Rows.map Grid.ofRows
private theorem box12112_21_gram183_run0_eq : (box12112_21_gram182_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram183_run0 := by decide +kernel

private theorem box12112_21_gram183_run : box12112_21_gram182_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram183_run0 :=
  box12112_21_gram183_run0_eq

def box12112_21_gram183 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram183_checked : box12112_21_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram183_run (by decide +kernel)

private theorem box12112_21_gram184_run : box12112_21_gram182_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram182_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram182_right

private def box12112_21_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram182_right 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram184_left : Option (Grid 12) := box12112_21_gram184_leftRows.map Grid.ofRows
private theorem box12112_21_gram184_left_eq : splitChild? row12112Orientation.signs box12112_21_gram182_right 0 0 2 3 (36249428774579) false = box12112_21_gram184_left := by decide +kernel

private def box12112_21_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram182_right 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram184_right : Option (Grid 12) := box12112_21_gram184_rightRows.map Grid.ofRows
private theorem box12112_21_gram184_right_eq : splitChild? row12112Orientation.signs box12112_21_gram182_right 0 0 2 3 (36249428774579) true = box12112_21_gram184_right := by decide +kernel

private def box12112_21_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram184_left.bind (run row12112Orientation.signs 8 0xb1657283516386326532613251322130))).map Grid.toRows)
private def box12112_21_gram185_run0 : Option (Grid 12) := box12112_21_gram185_run0Rows.map Grid.ofRows
private theorem box12112_21_gram185_run0_eq : (box12112_21_gram184_left.bind (run row12112Orientation.signs 8 0xb1657283516386326532613251322130)) = box12112_21_gram185_run0 := by decide +kernel

private theorem box12112_21_gram185_run : box12112_21_gram184_left.bind (run row12112Orientation.signs 8 0xb1657283516386326532613251322130) = box12112_21_gram185_run0 :=
  box12112_21_gram185_run0_eq

private def box12112_21_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram185_run0 0 0 3 6 (-11659152514847) false).map Grid.toRows)
private def box12112_21_gram185_left : Option (Grid 12) := box12112_21_gram185_leftRows.map Grid.ofRows
private theorem box12112_21_gram185_left_eq : splitChild? row12112Orientation.signs box12112_21_gram185_run0 0 0 3 6 (-11659152514847) false = box12112_21_gram185_left := by decide +kernel

private def box12112_21_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram185_run0 0 0 3 6 (-11659152514847) true).map Grid.toRows)
private def box12112_21_gram185_right : Option (Grid 12) := box12112_21_gram185_rightRows.map Grid.ofRows
private theorem box12112_21_gram185_right_eq : splitChild? row12112Orientation.signs box12112_21_gram185_run0 0 0 3 6 (-11659152514847) true = box12112_21_gram185_right := by decide +kernel

private def box12112_21_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram185_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b3729365b2639582b372b2639286b376728586737563a05276327132927172857683756350628632763261326032))).map Grid.toRows)
private def box12112_21_gram186_run0 : Option (Grid 12) := box12112_21_gram186_run0Rows.map Grid.ofRows
private theorem box12112_21_gram186_run0_eq : (box12112_21_gram185_left.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b3729365b2639582b372b2639286b376728586737563a05276327132927172857683756350628632763261326032)) = box12112_21_gram186_run0 := by decide +kernel

private def box12112_21_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram186_run0.bind (run row12112Orientation.signs 6 0xa285b263b372a8b5b863b563))).map Grid.toRows)
private def box12112_21_gram186_run32 : Option (Grid 12) := box12112_21_gram186_run32Rows.map Grid.ofRows
private theorem box12112_21_gram186_run32_eq : (box12112_21_gram186_run0.bind (run row12112Orientation.signs 6 0xa285b263b372a8b5b863b563)) = box12112_21_gram186_run32 := by decide +kernel

private theorem box12112_21_gram186_run : box12112_21_gram185_left.bind (run row12112Orientation.signs 38 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b3729365b2639582b372b2639286b376728586737563a05276327132927172857683756350628632763261326032) = box12112_21_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b3729365b2639582b372b2639286b376728586737563a05276327132927172857683756350628632763261326032 box12112_21_gram186_run0_eq (box12112_21_gram186_run32_eq)

private def box12112_21_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram186_run32 0 0 2 8 (-167842067756747) false).map Grid.toRows)
private def box12112_21_gram186_left : Option (Grid 12) := box12112_21_gram186_leftRows.map Grid.ofRows
private theorem box12112_21_gram186_left_eq : splitChild? row12112Orientation.signs box12112_21_gram186_run32 0 0 2 8 (-167842067756747) false = box12112_21_gram186_left := by decide +kernel

private def box12112_21_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram186_run32 0 0 2 8 (-167842067756747) true).map Grid.toRows)
private def box12112_21_gram186_right : Option (Grid 12) := box12112_21_gram186_rightRows.map Grid.ofRows
private theorem box12112_21_gram186_right_eq : splitChild? row12112Orientation.signs box12112_21_gram186_run32 0 0 2 8 (-167842067756747) true = box12112_21_gram186_right := by decide +kernel

private def box12112_21_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram186_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5635163b37291726532b132a941a15051baa0b8619792869176a8b5b1a57285a1947683758372839183b863b5635163b06365825382b0825082b372a1728632b13281328032))).map Grid.toRows)
private def box12112_21_gram187_run0 : Option (Grid 12) := box12112_21_gram187_run0Rows.map Grid.ofRows
private theorem box12112_21_gram187_run0_eq : (box12112_21_gram186_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5635163b37291726532b132a941a15051baa0b8619792869176a8b5b1a57285a1947683758372839183b863b5635163b06365825382b0825082b372a1728632b13281328032)) = box12112_21_gram187_run0 := by decide +kernel

private def box12112_21_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram187_run0.bind (run row12112Orientation.signs 5 0xb1a5a194b5635163b372))).map Grid.toRows)
private def box12112_21_gram187_run32 : Option (Grid 12) := box12112_21_gram187_run32Rows.map Grid.ofRows
private theorem box12112_21_gram187_run32_eq : (box12112_21_gram187_run0.bind (run row12112Orientation.signs 5 0xb1a5a194b5635163b372)) = box12112_21_gram187_run32 := by decide +kernel

private theorem box12112_21_gram187_run : box12112_21_gram186_left.bind (run row12112Orientation.signs 37 0xb1a5a194b5635163b37291726532b132a941a15051baa0b8619792869176a8b5b1a57285a1947683758372839183b863b5635163b06365825382b0825082b372a1728632b13281328032) = box12112_21_gram187_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a194b5635163b37291726532b132a941a15051baa0b8619792869176a8b5b1a57285a1947683758372839183b863b5635163b06365825382b0825082b372a1728632b13281328032 box12112_21_gram187_run0_eq (box12112_21_gram187_run32_eq)

def box12112_21_gram187 : Tree 12 := .close 37 0xb1a5a194b5635163b37291726532b132a941a15051baa0b8619792869176a8b5b1a57285a1947683758372839183b863b5635163b06365825382b0825082b372a1728632b13281328032
private theorem box12112_21_gram187_checked : box12112_21_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram187_run (by decide +kernel)

private def box12112_21_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram186_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b2635163b063b372a172b13271327032a051a7216197a8b5a285a194b863b563b2635163b372a172917265329286a8b57285b863b56375635382b082508286528032))).map Grid.toRows)
private def box12112_21_gram188_run0 : Option (Grid 12) := box12112_21_gram188_run0Rows.map Grid.ofRows
private theorem box12112_21_gram188_run0_eq : (box12112_21_gram186_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b2635163b063b372a172b13271327032a051a7216197a8b5a285a194b863b563b2635163b372a172917265329286a8b57285b863b56375635382b082508286528032)) = box12112_21_gram188_run0 := by decide +kernel

private def box12112_21_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram188_run0.bind (run row12112Orientation.signs 19 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b263))).map Grid.toRows)
private def box12112_21_gram188_run32 : Option (Grid 12) := box12112_21_gram188_run32Rows.map Grid.ofRows
private theorem box12112_21_gram188_run32_eq : (box12112_21_gram188_run0.bind (run row12112Orientation.signs 19 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b263)) = box12112_21_gram188_run32 := by decide +kernel

private theorem box12112_21_gram188_run : box12112_21_gram186_right.bind (run row12112Orientation.signs 51 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b2635163b063b372a172b13271327032a051a7216197a8b5a285a194b863b563b2635163b372a172917265329286a8b57285b863b56375635382b082508286528032) = box12112_21_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b2635163b063b372a172b13271327032a051a7216197a8b5a285a194b863b563b2635163b372a172917265329286a8b57285b863b56375635382b082508286528032 box12112_21_gram188_run0_eq (box12112_21_gram188_run32_eq)

def box12112_21_gram188 : Tree 12 := .close 51 0xa6b3a653b372a372a251a721a321a150a31051baa0b8a3b7a0b7a8b5b1a5a285b863b563b2635163b063b372a172b13271327032a051a7216197a8b5a285a194b863b563b2635163b372a172917265329286a8b57285b863b56375635382b082508286528032
private theorem box12112_21_gram188_checked : box12112_21_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram188_run (by decide +kernel)

def box12112_21_gram186 : Tree 12 := .split 38 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b3729365b2639582b372b2639286b376728586737563a05276327132927172857683756350628632763261326032 2 8 (-167842067756747) box12112_21_gram187 box12112_21_gram188
private theorem box12112_21_gram186_checked : box12112_21_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram186_run box12112_21_gram186_left_eq box12112_21_gram186_right_eq box12112_21_gram187_checked box12112_21_gram188_checked

private def box12112_21_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram185_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271b263b372b263b37291727132928672857563b263a052b376768350628652653261326032))).map Grid.toRows)
private def box12112_21_gram189_run0 : Option (Grid 12) := box12112_21_gram189_run0Rows.map Grid.ofRows
private theorem box12112_21_gram189_run0_eq : (box12112_21_gram185_right.bind (run row12112Orientation.signs 32 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271b263b372b263b37291727132928672857563b263a052b376768350628652653261326032)) = box12112_21_gram189_run0 := by decide +kernel

private def box12112_21_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram189_run0.bind (run row12112Orientation.signs 9 0xa285b263b372a8b5b863b563b263b372b263))).map Grid.toRows)
private def box12112_21_gram189_run32 : Option (Grid 12) := box12112_21_gram189_run32Rows.map Grid.ofRows
private theorem box12112_21_gram189_run32_eq : (box12112_21_gram189_run0.bind (run row12112Orientation.signs 9 0xa285b263b372a8b5b863b563b263b372b263)) = box12112_21_gram189_run32 := by decide +kernel

private theorem box12112_21_gram189_run : box12112_21_gram185_right.bind (run row12112Orientation.signs 41 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271b263b372b263b37291727132928672857563b263a052b376768350628652653261326032) = box12112_21_gram189_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271b263b372b263b37291727132928672857563b263a052b376768350628652653261326032 box12112_21_gram189_run0_eq (box12112_21_gram189_run32_eq)

private def box12112_21_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram189_run32 0 0 2 8 (-167842067756747) false).map Grid.toRows)
private def box12112_21_gram189_left : Option (Grid 12) := box12112_21_gram189_leftRows.map Grid.ofRows
private theorem box12112_21_gram189_left_eq : splitChild? row12112Orientation.signs box12112_21_gram189_run32 0 0 2 8 (-167842067756747) false = box12112_21_gram189_left := by decide +kernel

private def box12112_21_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram189_run32 0 0 2 8 (-167842067756747) true).map Grid.toRows)
private def box12112_21_gram189_right : Option (Grid 12) := box12112_21_gram189_rightRows.map Grid.ofRows
private theorem box12112_21_gram189_right_eq : splitChild? row12112Orientation.signs box12112_21_gram189_run32 0 0 2 8 (-167842067756747) true = box12112_21_gram189_right := by decide +kernel

private def box12112_21_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram189_left.bind (run row12112Orientation.signs 28 0xb1a2a152b132a2b1a251a150215051baa0b8a8b5b1a5a1949183b863b563b26381635163b06365825382b0825082b372a1728632b1328032))).map Grid.toRows)
private def box12112_21_gram190_run0 : Option (Grid 12) := box12112_21_gram190_run0Rows.map Grid.ofRows
private theorem box12112_21_gram190_run0_eq : (box12112_21_gram189_left.bind (run row12112Orientation.signs 28 0xb1a2a152b132a2b1a251a150215051baa0b8a8b5b1a5a1949183b863b563b26381635163b06365825382b0825082b372a1728632b1328032)) = box12112_21_gram190_run0 := by decide +kernel

private theorem box12112_21_gram190_run : box12112_21_gram189_left.bind (run row12112Orientation.signs 28 0xb1a2a152b132a2b1a251a150215051baa0b8a8b5b1a5a1949183b863b563b26381635163b06365825382b0825082b372a1728632b1328032) = box12112_21_gram190_run0 :=
  box12112_21_gram190_run0_eq

def box12112_21_gram190 : Tree 12 := .close 28 0xb1a2a152b132a2b1a251a150215051baa0b8a8b5b1a5a1949183b863b563b26381635163b06365825382b0825082b372a1728632b1328032
private theorem box12112_21_gram190_checked : box12112_21_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram190_run (by decide +kernel)

private def box12112_21_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram189_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a15051baa0b8a8b5b1a5a194b863b563b2635163b063b082b372a17291726532b132928672855382508286528032))).map Grid.toRows)
private def box12112_21_gram191_run0 : Option (Grid 12) := box12112_21_gram191_run0Rows.map Grid.ofRows
private theorem box12112_21_gram191_run0_eq : (box12112_21_gram189_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a15051baa0b8a8b5b1a5a194b863b563b2635163b063b082b372a17291726532b132928672855382508286528032)) = box12112_21_gram191_run0 := by decide +kernel

private theorem box12112_21_gram191_run : box12112_21_gram189_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a15051baa0b8a8b5b1a5a194b863b563b2635163b063b082b372a17291726532b132928672855382508286528032) = box12112_21_gram191_run0 :=
  box12112_21_gram191_run0_eq

def box12112_21_gram191 : Tree 12 := .close 27 0x51bab1a5b563b372a15051baa0b8a8b5b1a5a194b863b563b2635163b063b082b372a17291726532b132928672855382508286528032
private theorem box12112_21_gram191_checked : box12112_21_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram191_run (by decide +kernel)

def box12112_21_gram189 : Tree 12 := .split 41 0xa285b263b372a8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271b263b372b263b37291727132928672857563b263a052b376768350628652653261326032 2 8 (-167842067756747) box12112_21_gram190 box12112_21_gram191
private theorem box12112_21_gram189_checked : box12112_21_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram189_run box12112_21_gram189_left_eq box12112_21_gram189_right_eq box12112_21_gram190_checked box12112_21_gram191_checked

def box12112_21_gram185 : Tree 12 := .split 8 0xb1657283516386326532613251322130 3 6 (-11659152514847) box12112_21_gram186 box12112_21_gram189
private theorem box12112_21_gram185_checked : box12112_21_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram184_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram185_run box12112_21_gram185_left_eq box12112_21_gram185_right_eq box12112_21_gram186_checked box12112_21_gram189_checked

private def box12112_21_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram184_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram192_run0 : Option (Grid 12) := box12112_21_gram192_run0Rows.map Grid.ofRows
private theorem box12112_21_gram192_run0_eq : (box12112_21_gram184_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram192_run0 := by decide +kernel

private theorem box12112_21_gram192_run : box12112_21_gram184_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram192_run0 :=
  box12112_21_gram192_run0_eq

def box12112_21_gram192 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram192_checked : box12112_21_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram192_run (by decide +kernel)

def box12112_21_gram184 : Tree 12 := .split 0 0x0 2 3 (36249428774579) box12112_21_gram185 box12112_21_gram192
private theorem box12112_21_gram184_checked : box12112_21_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram184_run box12112_21_gram184_left_eq box12112_21_gram184_right_eq box12112_21_gram185_checked box12112_21_gram192_checked

def box12112_21_gram182 : Tree 12 := .split 0 0x0 2 8 (-173557726379322) box12112_21_gram183 box12112_21_gram184
private theorem box12112_21_gram182_checked : box12112_21_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram182_run box12112_21_gram182_left_eq box12112_21_gram182_right_eq box12112_21_gram183_checked box12112_21_gram184_checked

def box12112_21_gram170 : Tree 12 := .split 0 0x0 3 6 (-17591877666999) box12112_21_gram171 box12112_21_gram182
private theorem box12112_21_gram170_checked : box12112_21_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram170_run box12112_21_gram170_left_eq box12112_21_gram170_right_eq box12112_21_gram171_checked box12112_21_gram182_checked

private def box12112_21_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram169_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram193_run0 : Option (Grid 12) := box12112_21_gram193_run0Rows.map Grid.ofRows
private theorem box12112_21_gram193_run0_eq : (box12112_21_gram169_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram193_run0 := by decide +kernel

private theorem box12112_21_gram193_run : box12112_21_gram169_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram193_run0 :=
  box12112_21_gram193_run0_eq

def box12112_21_gram193 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram193_checked : box12112_21_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram193_run (by decide +kernel)

def box12112_21_gram169 : Tree 12 := .split 0 0x0 2 3 (47548255356798) box12112_21_gram170 box12112_21_gram193
private theorem box12112_21_gram169_checked : box12112_21_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram169_run box12112_21_gram169_left_eq box12112_21_gram169_right_eq box12112_21_gram170_checked box12112_21_gram193_checked

def box12112_21_gram167 : Tree 12 := .split 0 0x0 2 8 (-184989043624473) box12112_21_gram168 box12112_21_gram169
theorem box12112_21_gram167_checked : box12112_21_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram166_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram167_run box12112_21_gram167_left_eq box12112_21_gram167_right_eq box12112_21_gram168_checked box12112_21_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
