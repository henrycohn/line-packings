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
private def box12112_29_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram120_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_29_gram121_run0 : Option (Grid 12) := box12112_29_gram121_run0Rows.map Grid.ofRows
private theorem box12112_29_gram121_run0_eq : (box12112_29_gram120_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram121_run0 := by decide +kernel

private theorem box12112_29_gram121_run : box12112_29_gram120_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram121_run0 :=
  box12112_29_gram121_run0_eq

private def box12112_29_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram121_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram121_left : Option (Grid 12) := box12112_29_gram121_leftRows.map Grid.ofRows
private theorem box12112_29_gram121_left_eq : splitChild? row12112Orientation.signs box12112_29_gram121_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram121_left := by decide +kernel

private def box12112_29_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram121_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram121_right : Option (Grid 12) := box12112_29_gram121_rightRows.map Grid.ofRows
private theorem box12112_29_gram121_right_eq : splitChild? row12112Orientation.signs box12112_29_gram121_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram121_right := by decide +kernel

private def box12112_29_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram121_left.bind (run row12112Orientation.signs 3 0x867372636132))).map Grid.toRows)
private def box12112_29_gram122_run0 : Option (Grid 12) := box12112_29_gram122_run0Rows.map Grid.ofRows
private theorem box12112_29_gram122_run0_eq : (box12112_29_gram121_left.bind (run row12112Orientation.signs 3 0x867372636132)) = box12112_29_gram122_run0 := by decide +kernel

private theorem box12112_29_gram122_run : box12112_29_gram121_left.bind (run row12112Orientation.signs 3 0x867372636132) = box12112_29_gram122_run0 :=
  box12112_29_gram122_run0_eq

private def box12112_29_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram122_run0 0 0 2 8 (-149797387135465) false).map Grid.toRows)
private def box12112_29_gram122_left : Option (Grid 12) := box12112_29_gram122_leftRows.map Grid.ofRows
private theorem box12112_29_gram122_left_eq : splitChild? row12112Orientation.signs box12112_29_gram122_run0 0 0 2 8 (-149797387135465) false = box12112_29_gram122_left := by decide +kernel

private def box12112_29_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram122_run0 0 0 2 8 (-149797387135465) true).map Grid.toRows)
private def box12112_29_gram122_right : Option (Grid 12) := box12112_29_gram122_rightRows.map Grid.ofRows
private theorem box12112_29_gram122_right_eq : splitChild? row12112Orientation.signs box12112_29_gram122_run0 0 0 2 8 (-149797387135465) true = box12112_29_gram122_right := by decide +kernel

private def box12112_29_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram122_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_29_gram123_run0 : Option (Grid 12) := box12112_29_gram123_run0Rows.map Grid.ofRows
private theorem box12112_29_gram123_run0_eq : (box12112_29_gram122_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_29_gram123_run0 := by decide +kernel

private theorem box12112_29_gram123_run : box12112_29_gram122_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_29_gram123_run0 :=
  box12112_29_gram123_run0_eq

private def box12112_29_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram123_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram123_left : Option (Grid 12) := box12112_29_gram123_leftRows.map Grid.ofRows
private theorem box12112_29_gram123_left_eq : splitChild? row12112Orientation.signs box12112_29_gram123_run0 0 0 2 3 (35376218787846) false = box12112_29_gram123_left := by decide +kernel

private def box12112_29_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram123_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram123_right : Option (Grid 12) := box12112_29_gram123_rightRows.map Grid.ofRows
private theorem box12112_29_gram123_right_eq : splitChild? row12112Orientation.signs box12112_29_gram123_run0 0 0 2 3 (35376218787846) true = box12112_29_gram123_right := by decide +kernel

private def box12112_29_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram123_left.bind (run row12112Orientation.signs 6 0x7132a1947283917271322130))).map Grid.toRows)
private def box12112_29_gram124_run0 : Option (Grid 12) := box12112_29_gram124_run0Rows.map Grid.ofRows
private theorem box12112_29_gram124_run0_eq : (box12112_29_gram123_left.bind (run row12112Orientation.signs 6 0x7132a1947283917271322130)) = box12112_29_gram124_run0 := by decide +kernel

private theorem box12112_29_gram124_run : box12112_29_gram123_left.bind (run row12112Orientation.signs 6 0x7132a1947283917271322130) = box12112_29_gram124_run0 :=
  box12112_29_gram124_run0_eq

private def box12112_29_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram124_run0 0 0 3 6 (-43225506668880) false).map Grid.toRows)
private def box12112_29_gram124_left : Option (Grid 12) := box12112_29_gram124_leftRows.map Grid.ofRows
private theorem box12112_29_gram124_left_eq : splitChild? row12112Orientation.signs box12112_29_gram124_run0 0 0 3 6 (-43225506668880) false = box12112_29_gram124_left := by decide +kernel

private def box12112_29_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram124_run0 0 0 3 6 (-43225506668880) true).map Grid.toRows)
private def box12112_29_gram124_right : Option (Grid 12) := box12112_29_gram124_rightRows.map Grid.ofRows
private theorem box12112_29_gram124_right_eq : splitChild? row12112Orientation.signs box12112_29_gram124_run0 0 0 3 6 (-43225506668880) true = box12112_29_gram124_right := by decide +kernel

private def box12112_29_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram124_left.bind (run row12112Orientation.signs 12 0x917697839365958292719286768386737263863265326132))).map Grid.toRows)
private def box12112_29_gram125_run0 : Option (Grid 12) := box12112_29_gram125_run0Rows.map Grid.ofRows
private theorem box12112_29_gram125_run0_eq : (box12112_29_gram124_left.bind (run row12112Orientation.signs 12 0x917697839365958292719286768386737263863265326132)) = box12112_29_gram125_run0 := by decide +kernel

private theorem box12112_29_gram125_run : box12112_29_gram124_left.bind (run row12112Orientation.signs 12 0x917697839365958292719286768386737263863265326132) = box12112_29_gram125_run0 :=
  box12112_29_gram125_run0_eq

private def box12112_29_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram125_run0 0 0 2 8 (-154875572790847) false).map Grid.toRows)
private def box12112_29_gram125_left : Option (Grid 12) := box12112_29_gram125_leftRows.map Grid.ofRows
private theorem box12112_29_gram125_left_eq : splitChild? row12112Orientation.signs box12112_29_gram125_run0 0 0 2 8 (-154875572790847) false = box12112_29_gram125_left := by decide +kernel

private def box12112_29_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram125_run0 0 0 2 8 (-154875572790847) true).map Grid.toRows)
private def box12112_29_gram125_right : Option (Grid 12) := box12112_29_gram125_rightRows.map Grid.ofRows
private theorem box12112_29_gram125_right_eq : splitChild? row12112Orientation.signs box12112_29_gram125_run0 0 0 2 8 (-154875572790847) true = box12112_29_gram125_right := by decide +kernel

private def box12112_29_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram125_left.bind (run row12112Orientation.signs 18 0x972172982197978392639163619792869176936576839563958265825382863271329271))).map Grid.toRows)
private def box12112_29_gram126_run0 : Option (Grid 12) := box12112_29_gram126_run0Rows.map Grid.ofRows
private theorem box12112_29_gram126_run0_eq : (box12112_29_gram125_left.bind (run row12112Orientation.signs 18 0x972172982197978392639163619792869176936576839563958265825382863271329271)) = box12112_29_gram126_run0 := by decide +kernel

private theorem box12112_29_gram126_run : box12112_29_gram125_left.bind (run row12112Orientation.signs 18 0x972172982197978392639163619792869176936576839563958265825382863271329271) = box12112_29_gram126_run0 :=
  box12112_29_gram126_run0_eq

def box12112_29_gram126 : Tree 12 := .close 18 0x972172982197978392639163619792869176936576839563958265825382863271329271
private theorem box12112_29_gram126_checked : box12112_29_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram126_run (by decide +kernel)

private def box12112_29_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram125_right.bind (run row12112Orientation.signs 4 0x3296927692837283))).map Grid.toRows)
private def box12112_29_gram127_run0 : Option (Grid 12) := box12112_29_gram127_run0Rows.map Grid.ofRows
private theorem box12112_29_gram127_run0_eq : (box12112_29_gram125_right.bind (run row12112Orientation.signs 4 0x3296927692837283)) = box12112_29_gram127_run0 := by decide +kernel

private theorem box12112_29_gram127_run : box12112_29_gram125_right.bind (run row12112Orientation.signs 4 0x3296927692837283) = box12112_29_gram127_run0 :=
  box12112_29_gram127_run0_eq

def box12112_29_gram127 : Tree 12 := .close 4 0x3296927692837283
private theorem box12112_29_gram127_checked : box12112_29_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram127_run (by decide +kernel)

def box12112_29_gram125 : Tree 12 := .split 12 0x917697839365958292719286768386737263863265326132 2 8 (-154875572790847) box12112_29_gram126 box12112_29_gram127
private theorem box12112_29_gram125_checked : box12112_29_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram125_run box12112_29_gram125_left_eq box12112_29_gram125_right_eq box12112_29_gram126_checked box12112_29_gram127_checked

private def box12112_29_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram124_right.bind (run row12112Orientation.signs 18 0x84916197917697838163619793659582a052927192869176768386735062653261326032))).map Grid.toRows)
private def box12112_29_gram128_run0 : Option (Grid 12) := box12112_29_gram128_run0Rows.map Grid.ofRows
private theorem box12112_29_gram128_run0_eq : (box12112_29_gram124_right.bind (run row12112Orientation.signs 18 0x84916197917697838163619793659582a052927192869176768386735062653261326032)) = box12112_29_gram128_run0 := by decide +kernel

private theorem box12112_29_gram128_run : box12112_29_gram124_right.bind (run row12112Orientation.signs 18 0x84916197917697838163619793659582a052927192869176768386735062653261326032) = box12112_29_gram128_run0 :=
  box12112_29_gram128_run0_eq

private def box12112_29_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram128_run0 0 0 2 8 (-154875572790847) false).map Grid.toRows)
private def box12112_29_gram128_left : Option (Grid 12) := box12112_29_gram128_leftRows.map Grid.ofRows
private theorem box12112_29_gram128_left_eq : splitChild? row12112Orientation.signs box12112_29_gram128_run0 0 0 2 8 (-154875572790847) false = box12112_29_gram128_left := by decide +kernel

private def box12112_29_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram128_run0 0 0 2 8 (-154875572790847) true).map Grid.toRows)
private def box12112_29_gram128_right : Option (Grid 12) := box12112_29_gram128_rightRows.map Grid.ofRows
private theorem box12112_29_gram128_right_eq : splitChild? row12112Orientation.signs box12112_29_gram128_run0 0 0 2 8 (-154875572790847) true = box12112_29_gram128_right := by decide +kernel

private def box12112_29_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram128_left.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a051619791767285936590659783b263816351632163958275326532713270328491439161979286b37691767285936576837583728375638163958265825382508286328032))).map Grid.toRows)
private def box12112_29_gram129_run0 : Option (Grid 12) := box12112_29_gram129_run0Rows.map Grid.ofRows
private theorem box12112_29_gram129_run0_eq : (box12112_29_gram128_left.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a051619791767285936590659783b263816351632163958275326532713270328491439161979286b37691767285936576837583728375638163958265825382508286328032)) = box12112_29_gram129_run0 := by decide +kernel

private def box12112_29_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram129_run0.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a05161979176))).map Grid.toRows)
private def box12112_29_gram129_run32 : Option (Grid 12) := box12112_29_gram129_run32Rows.map Grid.ofRows
private theorem box12112_29_gram129_run32_eq : (box12112_29_gram129_run0.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a05161979176)) = box12112_29_gram129_run32 := by decide +kernel

private def box12112_29_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram129_run32.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176))).map Grid.toRows)
private def box12112_29_gram129_run64 : Option (Grid 12) := box12112_29_gram129_run64Rows.map Grid.ofRows
private theorem box12112_29_gram129_run64_eq : (box12112_29_gram129_run32.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176)) = box12112_29_gram129_run64 := by decide +kernel

private def box12112_29_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram129_run64.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b432713240819271))).map Grid.toRows)
private def box12112_29_gram129_run96 : Option (Grid 12) := box12112_29_gram129_run96Rows.map Grid.ofRows
private theorem box12112_29_gram129_run96_eq : (box12112_29_gram129_run64.bind (run row12112Orientation.signs 32 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b432713240819271)) = box12112_29_gram129_run96 := by decide +kernel

private def box12112_29_gram129_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram129_run96.bind (run row12112Orientation.signs 24 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721))).map Grid.toRows)
private def box12112_29_gram129_run128 : Option (Grid 12) := box12112_29_gram129_run128Rows.map Grid.ofRows
private theorem box12112_29_gram129_run128_eq : (box12112_29_gram129_run96.bind (run row12112Orientation.signs 24 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721)) = box12112_29_gram129_run128 := by decide +kernel

private theorem box12112_29_gram129_run : box12112_29_gram128_left.bind (run row12112Orientation.signs 152 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a051619791767285936590659783b263816351632163958275326532713270328491439161979286b37691767285936576837583728375638163958265825382508286328032) = box12112_29_gram129_run128 :=
  run_from_eq row12112Orientation.signs 32 120 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a051619791767285936590659783b263816351632163958275326532713270328491439161979286b37691767285936576837583728375638163958265825382508286328032 box12112_29_gram129_run0_eq (run_from_eq row12112Orientation.signs 32 88 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a05161979176 box12112_29_gram129_run32_eq (run_from_eq row12112Orientation.signs 32 56 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176 box12112_29_gram129_run64_eq (run_from_eq row12112Orientation.signs 32 24 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b432713240819271 box12112_29_gram129_run96_eq (box12112_29_gram129_run128_eq))))

def box12112_29_gram129 : Tree 12 := .close 152 0x3296927672a4927442a34263a25374a2a3724372a342743264324271432174ba42632163a2534372643271324271a721a321432174baa1946194a98442632163a253a1727132a3416431a721432184904398a3b793659065a1946194a98442632163a2539582a172b4327132408192719071a341643142316031a721432184904398a3b761979176a2859065a194a984978342638163216371324081907143616431423160318490a840439861979176936590659783816321639582408192719071436184906480619791767285936590659783816321639582b3727532713270328491408192719071a051619791767285936590659783b263816351632163958275326532713270328491439161979286b37691767285936576837583728375638163958265825382508286328032
private theorem box12112_29_gram129_checked : box12112_29_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram129_run (by decide +kernel)

private def box12112_29_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram128_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b172917293626532813271324391849043987298619721975396936590659783b863b2639263b1639582b372917293625062763265327132849140819031403143989286b276917693657683928372838163958265825382508286328032))).map Grid.toRows)
private def box12112_29_gram130_run0 : Option (Grid 12) := box12112_29_gram130_run0Rows.map Grid.ofRows
private theorem box12112_29_gram130_run0_eq : (box12112_29_gram128_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b172917293626532813271324391849043987298619721975396936590659783b863b2639263b1639582b372917293625062763265327132849140819031403143989286b276917693657683928372838163958265825382508286328032)) = box12112_29_gram130_run0 := by decide +kernel

private def box12112_29_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram130_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b17291729362653281327132439184904398729861972197539693659065))).map Grid.toRows)
private def box12112_29_gram130_run32 : Option (Grid 12) := box12112_29_gram130_run32Rows.map Grid.ofRows
private theorem box12112_29_gram130_run32_eq : (box12112_29_gram130_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b17291729362653281327132439184904398729861972197539693659065)) = box12112_29_gram130_run32 := by decide +kernel

private theorem box12112_29_gram130_run : box12112_29_gram128_right.bind (run row12112Orientation.signs 59 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b172917293626532813271324391849043987298619721975396936590659783b863b2639263b1639582b372917293625062763265327132849140819031403143989286b276917693657683928372838163958265825382508286328032) = box12112_29_gram130_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b172917293626532813271324391849043987298619721975396936590659783b863b2639263b1639582b372917293625062763265327132849140819031403143989286b276917693657683928372838163958265825382508286328032 box12112_29_gram130_run0_eq (box12112_29_gram130_run32_eq)

def box12112_29_gram130 : Tree 12 := .close 59 0x51baa1b8a8b5b1948194b983b483b563b1635163b872b372b172917293626532813271324391849043987298619721975396936590659783b863b2639263b1639582b372917293625062763265327132849140819031403143989286b276917693657683928372838163958265825382508286328032
private theorem box12112_29_gram130_checked : box12112_29_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram130_run (by decide +kernel)

def box12112_29_gram128 : Tree 12 := .split 18 0x84916197917697838163619793659582a052927192869176768386735062653261326032 2 8 (-154875572790847) box12112_29_gram129 box12112_29_gram130
private theorem box12112_29_gram128_checked : box12112_29_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram128_run box12112_29_gram128_left_eq box12112_29_gram128_right_eq box12112_29_gram129_checked box12112_29_gram130_checked

def box12112_29_gram124 : Tree 12 := .split 6 0x7132a1947283917271322130 3 6 (-43225506668880) box12112_29_gram125 box12112_29_gram128
private theorem box12112_29_gram124_checked : box12112_29_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram124_run box12112_29_gram124_left_eq box12112_29_gram124_right_eq box12112_29_gram125_checked box12112_29_gram128_checked

private def box12112_29_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram123_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130))).map Grid.toRows)
private def box12112_29_gram131_run0 : Option (Grid 12) := box12112_29_gram131_run0Rows.map Grid.ofRows
private theorem box12112_29_gram131_run0_eq : (box12112_29_gram123_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130)) = box12112_29_gram131_run0 := by decide +kernel

private theorem box12112_29_gram131_run : box12112_29_gram123_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130) = box12112_29_gram131_run0 :=
  box12112_29_gram131_run0_eq

def box12112_29_gram131 : Tree 12 := .close 7 0x6321619776839172863271322130
private theorem box12112_29_gram131_checked : box12112_29_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram123_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram131_run (by decide +kernel)

def box12112_29_gram123 : Tree 12 := .split 3 0x928672838632 2 3 (35376218787846) box12112_29_gram124 box12112_29_gram131
private theorem box12112_29_gram123_checked : box12112_29_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram123_run box12112_29_gram123_left_eq box12112_29_gram123_right_eq box12112_29_gram124_checked box12112_29_gram131_checked

private def box12112_29_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram122_right.bind (run row12112Orientation.signs 4 0x9286728381638632))).map Grid.toRows)
private def box12112_29_gram132_run0 : Option (Grid 12) := box12112_29_gram132_run0Rows.map Grid.ofRows
private theorem box12112_29_gram132_run0_eq : (box12112_29_gram122_right.bind (run row12112Orientation.signs 4 0x9286728381638632)) = box12112_29_gram132_run0 := by decide +kernel

private theorem box12112_29_gram132_run : box12112_29_gram122_right.bind (run row12112Orientation.signs 4 0x9286728381638632) = box12112_29_gram132_run0 :=
  box12112_29_gram132_run0_eq

private def box12112_29_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram132_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram132_left : Option (Grid 12) := box12112_29_gram132_leftRows.map Grid.ofRows
private theorem box12112_29_gram132_left_eq : splitChild? row12112Orientation.signs box12112_29_gram132_run0 0 0 2 3 (35376218787846) false = box12112_29_gram132_left := by decide +kernel

private def box12112_29_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram132_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram132_right : Option (Grid 12) := box12112_29_gram132_rightRows.map Grid.ofRows
private theorem box12112_29_gram132_right_eq : splitChild? row12112Orientation.signs box12112_29_gram132_run0 0 0 2 3 (35376218787846) true = box12112_29_gram132_right := by decide +kernel

private def box12112_29_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram132_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372b832b532b032b263b372a051a194b263b163b3729172a0528073b2635163b3727132513270329286b27676837283538250628632653281326132603250322130))).map Grid.toRows)
private def box12112_29_gram133_run0 : Option (Grid 12) := box12112_29_gram133_run0Rows.map Grid.ofRows
private theorem box12112_29_gram133_run0_eq : (box12112_29_gram132_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372b832b532b032b263b372a051a194b263b163b3729172a0528073b2635163b3727132513270329286b27676837283538250628632653281326132603250322130)) = box12112_29_gram133_run0 := by decide +kernel

private def box12112_29_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram133_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372))).map Grid.toRows)
private def box12112_29_gram133_run32 : Option (Grid 12) := box12112_29_gram133_run32Rows.map Grid.ofRows
private theorem box12112_29_gram133_run32_eq : (box12112_29_gram133_run0.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372)) = box12112_29_gram133_run32 := by decide +kernel

private theorem box12112_29_gram133_run : box12112_29_gram132_left.bind (run row12112Orientation.signs 45 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372b832b532b032b263b372a051a194b263b163b3729172a0528073b2635163b3727132513270329286b27676837283538250628632653281326132603250322130) = box12112_29_gram133_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372b832b532b032b263b372a051a194b263b163b3729172a0528073b2635163b3727132513270329286b27676837283538250628632653281326132603250322130 box12112_29_gram133_run0_eq (box12112_29_gram133_run32_eq)

def box12112_29_gram133 : Tree 12 := .close 45 0x51baa1b8a8b5b1a5b832b532b132a180a0b8a8b5b263b063b372b832b532b032b263b372a051a194b263b163b3729172a0528073b2635163b3727132513270329286b27676837283538250628632653281326132603250322130
private theorem box12112_29_gram133_checked : box12112_29_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram133_run (by decide +kernel)

private def box12112_29_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram132_right.bind (run row12112Orientation.signs 9 0x829692639362927172839172863271322130))).map Grid.toRows)
private def box12112_29_gram134_run0 : Option (Grid 12) := box12112_29_gram134_run0Rows.map Grid.ofRows
private theorem box12112_29_gram134_run0_eq : (box12112_29_gram132_right.bind (run row12112Orientation.signs 9 0x829692639362927172839172863271322130)) = box12112_29_gram134_run0 := by decide +kernel

private theorem box12112_29_gram134_run : box12112_29_gram132_right.bind (run row12112Orientation.signs 9 0x829692639362927172839172863271322130) = box12112_29_gram134_run0 :=
  box12112_29_gram134_run0_eq

def box12112_29_gram134 : Tree 12 := .close 9 0x829692639362927172839172863271322130
private theorem box12112_29_gram134_checked : box12112_29_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram134_run (by decide +kernel)

def box12112_29_gram132 : Tree 12 := .split 4 0x9286728381638632 2 3 (35376218787846) box12112_29_gram133 box12112_29_gram134
private theorem box12112_29_gram132_checked : box12112_29_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram132_run box12112_29_gram132_left_eq box12112_29_gram132_right_eq box12112_29_gram133_checked box12112_29_gram134_checked

def box12112_29_gram122 : Tree 12 := .split 3 0x867372636132 2 8 (-149797387135465) box12112_29_gram123 box12112_29_gram132
private theorem box12112_29_gram122_checked : box12112_29_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram122_run box12112_29_gram122_left_eq box12112_29_gram122_right_eq box12112_29_gram123_checked box12112_29_gram132_checked

private def box12112_29_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram121_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_29_gram135_run0 : Option (Grid 12) := box12112_29_gram135_run0Rows.map Grid.ofRows
private theorem box12112_29_gram135_run0_eq : (box12112_29_gram121_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_29_gram135_run0 := by decide +kernel

private theorem box12112_29_gram135_run : box12112_29_gram121_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_29_gram135_run0 :=
  box12112_29_gram135_run0_eq

private def box12112_29_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram135_run0 0 0 2 8 (-149797387135465) false).map Grid.toRows)
private def box12112_29_gram135_left : Option (Grid 12) := box12112_29_gram135_leftRows.map Grid.ofRows
private theorem box12112_29_gram135_left_eq : splitChild? row12112Orientation.signs box12112_29_gram135_run0 0 0 2 8 (-149797387135465) false = box12112_29_gram135_left := by decide +kernel

private def box12112_29_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram135_run0 0 0 2 8 (-149797387135465) true).map Grid.toRows)
private def box12112_29_gram135_right : Option (Grid 12) := box12112_29_gram135_rightRows.map Grid.ofRows
private theorem box12112_29_gram135_right_eq : splitChild? row12112Orientation.signs box12112_29_gram135_run0 0 0 2 8 (-149797387135465) true = box12112_29_gram135_right := by decide +kernel

private def box12112_29_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram135_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram136_run0 : Option (Grid 12) := box12112_29_gram136_run0Rows.map Grid.ofRows
private theorem box12112_29_gram136_run0_eq : (box12112_29_gram135_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram136_run0 := by decide +kernel

private theorem box12112_29_gram136_run : box12112_29_gram135_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram136_run0 :=
  box12112_29_gram136_run0_eq

private def box12112_29_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram136_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram136_left : Option (Grid 12) := box12112_29_gram136_leftRows.map Grid.ofRows
private theorem box12112_29_gram136_left_eq : splitChild? row12112Orientation.signs box12112_29_gram136_run0 0 0 2 3 (35376218787846) false = box12112_29_gram136_left := by decide +kernel

private def box12112_29_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram136_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram136_right : Option (Grid 12) := box12112_29_gram136_rightRows.map Grid.ofRows
private theorem box12112_29_gram136_right_eq : splitChild? row12112Orientation.signs box12112_29_gram136_run0 0 0 2 3 (35376218787846) true = box12112_29_gram136_right := by decide +kernel

private def box12112_29_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram136_left.bind (run row12112Orientation.signs 8 0x7132b165728391728652653271322130))).map Grid.toRows)
private def box12112_29_gram137_run0 : Option (Grid 12) := box12112_29_gram137_run0Rows.map Grid.ofRows
private theorem box12112_29_gram137_run0_eq : (box12112_29_gram136_left.bind (run row12112Orientation.signs 8 0x7132b165728391728652653271322130)) = box12112_29_gram137_run0 := by decide +kernel

private theorem box12112_29_gram137_run : box12112_29_gram136_left.bind (run row12112Orientation.signs 8 0x7132b165728391728652653271322130) = box12112_29_gram137_run0 :=
  box12112_29_gram137_run0_eq

private def box12112_29_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram137_run0 0 0 3 6 (-31478765812536) false).map Grid.toRows)
private def box12112_29_gram137_left : Option (Grid 12) := box12112_29_gram137_leftRows.map Grid.ofRows
private theorem box12112_29_gram137_left_eq : splitChild? row12112Orientation.signs box12112_29_gram137_run0 0 0 3 6 (-31478765812536) false = box12112_29_gram137_left := by decide +kernel

private def box12112_29_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram137_run0 0 0 3 6 (-31478765812536) true).map Grid.toRows)
private def box12112_29_gram137_right : Option (Grid 12) := box12112_29_gram137_rightRows.map Grid.ofRows
private theorem box12112_29_gram137_right_eq : splitChild? row12112Orientation.signs box12112_29_gram137_run0 0 0 3 6 (-31478765812536) true = box12112_29_gram137_right := by decide +kernel

private def box12112_29_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram137_left.bind (run row12112Orientation.signs 4 0x5062763261326032))).map Grid.toRows)
private def box12112_29_gram138_run0 : Option (Grid 12) := box12112_29_gram138_run0Rows.map Grid.ofRows
private theorem box12112_29_gram138_run0_eq : (box12112_29_gram137_left.bind (run row12112Orientation.signs 4 0x5062763261326032)) = box12112_29_gram138_run0 := by decide +kernel

private theorem box12112_29_gram138_run : box12112_29_gram137_left.bind (run row12112Orientation.signs 4 0x5062763261326032) = box12112_29_gram138_run0 :=
  box12112_29_gram138_run0_eq

private def box12112_29_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram138_run0 0 0 2 8 (-154875572790847) false).map Grid.toRows)
private def box12112_29_gram138_left : Option (Grid 12) := box12112_29_gram138_leftRows.map Grid.ofRows
private theorem box12112_29_gram138_left_eq : splitChild? row12112Orientation.signs box12112_29_gram138_run0 0 0 2 8 (-154875572790847) false = box12112_29_gram138_left := by decide +kernel

private def box12112_29_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram138_run0 0 0 2 8 (-154875572790847) true).map Grid.toRows)
private def box12112_29_gram138_right : Option (Grid 12) := box12112_29_gram138_rightRows.map Grid.ofRows
private theorem box12112_29_gram138_right_eq : splitChild? row12112Orientation.signs box12112_29_gram138_run0 0 0 2 8 (-154875572790847) true = box12112_29_gram138_right := by decide +kernel

private def box12112_29_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram138_left.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b37264814081927190714361849064804310421061979176408190714031439890659783b26381637132703284916197917672859365816395829062753265327132927161979286b3769176a285728576837583728375635382508286328032))).map Grid.toRows)
private def box12112_29_gram139_run0 : Option (Grid 12) := box12112_29_gram139_run0Rows.map Grid.ofRows
private theorem box12112_29_gram139_run0_eq : (box12112_29_gram138_left.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b37264814081927190714361849064804310421061979176408190714031439890659783b26381637132703284916197917672859365816395829062753265327132927161979286b3769176a285728576837583728375635382508286328032)) = box12112_29_gram139_run0 := by decide +kernel

private def box12112_29_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_run0.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b372648140819271907143618490648043104210619791764081907140314398))).map Grid.toRows)
private def box12112_29_gram139_run32 : Option (Grid 12) := box12112_29_gram139_run32Rows.map Grid.ofRows
private theorem box12112_29_gram139_run32_eq : (box12112_29_gram139_run0.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b372648140819271907143618490648043104210619791764081907140314398)) = box12112_29_gram139_run32 := by decide +kernel

private def box12112_29_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_run32.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a98442639582))).map Grid.toRows)
private def box12112_29_gram139_run64 : Option (Grid 12) := box12112_29_gram139_run64Rows.map Grid.ofRows
private theorem box12112_29_gram139_run64_eq : (box12112_29_gram139_run32.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a98442639582)) = box12112_29_gram139_run64 := by decide +kernel

private def box12112_29_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_run64.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a341))).map Grid.toRows)
private def box12112_29_gram139_run96 : Option (Grid 12) := box12112_29_gram139_run96Rows.map Grid.ofRows
private theorem box12112_29_gram139_run96_eq : (box12112_29_gram139_run64.bind (run row12112Orientation.signs 32 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a341)) = box12112_29_gram139_run96 := by decide +kernel

private def box12112_29_gram139_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_run96.bind (run row12112Orientation.signs 7 0x72a461a4a16464a342a34263a163))).map Grid.toRows)
private def box12112_29_gram139_run128 : Option (Grid 12) := box12112_29_gram139_run128Rows.map Grid.ofRows
private theorem box12112_29_gram139_run128_eq : (box12112_29_gram139_run96.bind (run row12112Orientation.signs 7 0x72a461a4a16464a342a34263a163)) = box12112_29_gram139_run128 := by decide +kernel

private theorem box12112_29_gram139_run : box12112_29_gram138_left.bind (run row12112Orientation.signs 135 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b37264814081927190714361849064804310421061979176408190714031439890659783b26381637132703284916197917672859365816395829062753265327132927161979286b3769176a285728576837583728375635382508286328032) = box12112_29_gram139_run128 :=
  run_from_eq row12112Orientation.signs 32 103 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b37264814081927190714361849064804310421061979176408190714031439890659783b26381637132703284916197917672859365816395829062753265327132927161979286b3769176a285728576837583728375635382508286328032 box12112_29_gram139_run0_eq (run_from_eq row12112Orientation.signs 32 71 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b372648140819271907143618490648043104210619791764081907140314398 box12112_29_gram139_run32_eq (run_from_eq row12112Orientation.signs 32 39 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a98442639582 box12112_29_gram139_run64_eq (run_from_eq row12112Orientation.signs 32 7 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a341 box12112_29_gram139_run96_eq (box12112_29_gram139_run128_eq))))

private def box12112_29_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram139_run128 0 0 2 3 (32351671725843) false).map Grid.toRows)
private def box12112_29_gram139_left : Option (Grid 12) := box12112_29_gram139_leftRows.map Grid.ofRows
private theorem box12112_29_gram139_left_eq : splitChild? row12112Orientation.signs box12112_29_gram139_run128 0 0 2 3 (32351671725843) false = box12112_29_gram139_left := by decide +kernel

private def box12112_29_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram139_run128 0 0 2 3 (32351671725843) true).map Grid.toRows)
private def box12112_29_gram139_right : Option (Grid 12) := box12112_29_gram139_rightRows.map Grid.ofRows
private theorem box12112_29_gram139_right_eq : splitChild? row12112Orientation.signs box12112_29_gram139_run128 0 0 2 3 (32351671725843) true = box12112_29_gram139_right := by decide +kernel

private def box12112_29_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_left.bind (run row12112Orientation.signs 4 0xa432a27143212130))).map Grid.toRows)
private def box12112_29_gram140_run0 : Option (Grid 12) := box12112_29_gram140_run0Rows.map Grid.ofRows
private theorem box12112_29_gram140_run0_eq : (box12112_29_gram139_left.bind (run row12112Orientation.signs 4 0xa432a27143212130)) = box12112_29_gram140_run0 := by decide +kernel

private theorem box12112_29_gram140_run : box12112_29_gram139_left.bind (run row12112Orientation.signs 4 0xa432a27143212130) = box12112_29_gram140_run0 :=
  box12112_29_gram140_run0_eq

def box12112_29_gram140 : Tree 12 := .close 4 0xa432a27143212130
private theorem box12112_29_gram140_checked : box12112_29_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram140_run (by decide +kernel)

private def box12112_29_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram139_right.bind (run row12112Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box12112_29_gram141_run0 : Option (Grid 12) := box12112_29_gram141_run0Rows.map Grid.ofRows
private theorem box12112_29_gram141_run0_eq : (box12112_29_gram139_right.bind (run row12112Orientation.signs 2 0x63212130)) = box12112_29_gram141_run0 := by decide +kernel

private theorem box12112_29_gram141_run : box12112_29_gram139_right.bind (run row12112Orientation.signs 2 0x63212130) = box12112_29_gram141_run0 :=
  box12112_29_gram141_run0_eq

def box12112_29_gram141 : Tree 12 := .close 2 0x63212130
private theorem box12112_29_gram141_checked : box12112_29_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram141_run (by decide +kernel)

def box12112_29_gram139 : Tree 12 := .split 135 0x72a461a4a16464a342a34263a163a653a253a372a342a632743264327132a321432174baa194a96442632163a653a253a32143214398a3b79365a1946194a98442632163a253958264329271a3414231a721432184904398a172713240819071a1946194a984426381632163a253b4326432a3414231432184904398a3b7917693659065a1946194a984426395826432408192714231432143989783426343218490439893659065426381639582b37264814081927190714361849064804310421061979176408190714031439890659783b26381637132703284916197917672859365816395829062753265327132927161979286b3769176a285728576837583728375635382508286328032 2 3 (32351671725843) box12112_29_gram140 box12112_29_gram141
private theorem box12112_29_gram139_checked : box12112_29_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram139_run box12112_29_gram139_left_eq box12112_29_gram139_right_eq box12112_29_gram140_checked box12112_29_gram141_checked

private def box12112_29_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram138_right.bind (run row12112Orientation.signs 27 0x805151baa1b8a8b5b1a5b563b1635163b872b372b1726197a194b863b263b3729172653281327132b276927676837283816353828632))).map Grid.toRows)
private def box12112_29_gram142_run0 : Option (Grid 12) := box12112_29_gram142_run0Rows.map Grid.ofRows
private theorem box12112_29_gram142_run0_eq : (box12112_29_gram138_right.bind (run row12112Orientation.signs 27 0x805151baa1b8a8b5b1a5b563b1635163b872b372b1726197a194b863b263b3729172653281327132b276927676837283816353828632)) = box12112_29_gram142_run0 := by decide +kernel

private theorem box12112_29_gram142_run : box12112_29_gram138_right.bind (run row12112Orientation.signs 27 0x805151baa1b8a8b5b1a5b563b1635163b872b372b1726197a194b863b263b3729172653281327132b276927676837283816353828632) = box12112_29_gram142_run0 :=
  box12112_29_gram142_run0_eq

def box12112_29_gram142 : Tree 12 := .close 27 0x805151baa1b8a8b5b1a5b563b1635163b872b372b1726197a194b863b263b3729172653281327132b276927676837283816353828632
private theorem box12112_29_gram142_checked : box12112_29_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram142_run (by decide +kernel)

def box12112_29_gram138 : Tree 12 := .split 4 0x5062763261326032 2 8 (-154875572790847) box12112_29_gram139 box12112_29_gram142
private theorem box12112_29_gram138_checked : box12112_29_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram138_run box12112_29_gram138_left_eq box12112_29_gram138_right_eq box12112_29_gram139_checked box12112_29_gram142_checked

private def box12112_29_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram137_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_29_gram143_run0 : Option (Grid 12) := box12112_29_gram143_run0Rows.map Grid.ofRows
private theorem box12112_29_gram143_run0_eq : (box12112_29_gram137_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_29_gram143_run0 := by decide +kernel

private theorem box12112_29_gram143_run : box12112_29_gram137_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_29_gram143_run0 :=
  box12112_29_gram143_run0_eq

private def box12112_29_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram143_run0 0 0 2 8 (-154875572790847) false).map Grid.toRows)
private def box12112_29_gram143_left : Option (Grid 12) := box12112_29_gram143_leftRows.map Grid.ofRows
private theorem box12112_29_gram143_left_eq : splitChild? row12112Orientation.signs box12112_29_gram143_run0 0 0 2 8 (-154875572790847) false = box12112_29_gram143_left := by decide +kernel

private def box12112_29_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram143_run0 0 0 2 8 (-154875572790847) true).map Grid.toRows)
private def box12112_29_gram143_right : Option (Grid 12) := box12112_29_gram143_rightRows.map Grid.ofRows
private theorem box12112_29_gram143_right_eq : splitChild? row12112Orientation.signs box12112_29_gram143_run0 0 0 2 8 (-154875572790847) true = box12112_29_gram143_right := by decide +kernel

private def box12112_29_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram143_left.bind (run row12112Orientation.signs 11 0x9172713290717285a194917275329286728381638632))).map Grid.toRows)
private def box12112_29_gram144_run0 : Option (Grid 12) := box12112_29_gram144_run0Rows.map Grid.ofRows
private theorem box12112_29_gram144_run0_eq : (box12112_29_gram143_left.bind (run row12112Orientation.signs 11 0x9172713290717285a194917275329286728381638632)) = box12112_29_gram144_run0 := by decide +kernel

private theorem box12112_29_gram144_run : box12112_29_gram143_left.bind (run row12112Orientation.signs 11 0x9172713290717285a194917275329286728381638632) = box12112_29_gram144_run0 :=
  box12112_29_gram144_run0_eq

private def box12112_29_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram144_run0 0 0 2 3 (32351671725843) false).map Grid.toRows)
private def box12112_29_gram144_left : Option (Grid 12) := box12112_29_gram144_leftRows.map Grid.ofRows
private theorem box12112_29_gram144_left_eq : splitChild? row12112Orientation.signs box12112_29_gram144_run0 0 0 2 3 (32351671725843) false = box12112_29_gram144_left := by decide +kernel

private def box12112_29_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram144_run0 0 0 2 3 (32351671725843) true).map Grid.toRows)
private def box12112_29_gram144_right : Option (Grid 12) := box12112_29_gram144_rightRows.map Grid.ofRows
private theorem box12112_29_gram144_right_eq : splitChild? row12112Orientation.signs box12112_29_gram144_run0 0 0 2 3 (32351671725843) true = box12112_29_gram144_right := by decide +kernel

private def box12112_29_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram144_left.bind (run row12112Orientation.signs 32 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863b563b263b3726532b132813284914081907140519086b376b2767683728381635163958265825382506286326532813271326132803270326032849192712130))).map Grid.toRows)
private def box12112_29_gram145_run0 : Option (Grid 12) := box12112_29_gram145_run0Rows.map Grid.ofRows
private theorem box12112_29_gram145_run0_eq : (box12112_29_gram144_left.bind (run row12112Orientation.signs 32 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863b563b263b3726532b132813284914081907140519086b376b2767683728381635163958265825382506286326532813271326132803270326032849192712130)) = box12112_29_gram145_run0 := by decide +kernel

private def box12112_29_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram145_run0.bind (run row12112Orientation.signs 20 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863))).map Grid.toRows)
private def box12112_29_gram145_run32 : Option (Grid 12) := box12112_29_gram145_run32Rows.map Grid.ofRows
private theorem box12112_29_gram145_run32_eq : (box12112_29_gram145_run0.bind (run row12112Orientation.signs 20 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863)) = box12112_29_gram145_run32 := by decide +kernel

private theorem box12112_29_gram145_run : box12112_29_gram144_left.bind (run row12112Orientation.signs 52 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863b563b263b3726532b132813284914081907140519086b376b2767683728381635163958265825382506286326532813271326132803270326032849192712130) = box12112_29_gram145_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863b563b263b3726532b132813284914081907140519086b376b2767683728381635163958265825382506286326532813271326132803270326032849192712130 box12112_29_gram145_run0_eq (box12112_29_gram145_run32_eq)

def box12112_29_gram145 : Tree 12 := .close 52 0x51baa1b7b194b983b463b163b972b372b481648192714361a721849064804310b1a5a2859365b863b563b263b3726532b132813284914081907140519086b376b2767683728381635163958265825382506286326532813271326132803270326032849192712130
private theorem box12112_29_gram145_checked : box12112_29_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram145_run (by decide +kernel)

private def box12112_29_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram144_right.bind (run row12112Orientation.signs 22 0x9461643164804398619891729362849143917281819692869172936286328132713261328032603292712130))).map Grid.toRows)
private def box12112_29_gram146_run0 : Option (Grid 12) := box12112_29_gram146_run0Rows.map Grid.ofRows
private theorem box12112_29_gram146_run0_eq : (box12112_29_gram144_right.bind (run row12112Orientation.signs 22 0x9461643164804398619891729362849143917281819692869172936286328132713261328032603292712130)) = box12112_29_gram146_run0 := by decide +kernel

private theorem box12112_29_gram146_run : box12112_29_gram144_right.bind (run row12112Orientation.signs 22 0x9461643164804398619891729362849143917281819692869172936286328132713261328032603292712130) = box12112_29_gram146_run0 :=
  box12112_29_gram146_run0_eq

def box12112_29_gram146 : Tree 12 := .close 22 0x9461643164804398619891729362849143917281819692869172936286328132713261328032603292712130
private theorem box12112_29_gram146_checked : box12112_29_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram146_run (by decide +kernel)

def box12112_29_gram144 : Tree 12 := .split 11 0x9172713290717285a194917275329286728381638632 2 3 (32351671725843) box12112_29_gram145 box12112_29_gram146
private theorem box12112_29_gram144_checked : box12112_29_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram143_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram144_run box12112_29_gram144_left_eq box12112_29_gram144_right_eq box12112_29_gram145_checked box12112_29_gram146_checked

private def box12112_29_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram143_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172b2769276768372838163658253828632))).map Grid.toRows)
private def box12112_29_gram147_run0 : Option (Grid 12) := box12112_29_gram147_run0Rows.map Grid.ofRows
private theorem box12112_29_gram147_run0_eq : (box12112_29_gram143_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172b2769276768372838163658253828632)) = box12112_29_gram147_run0 := by decide +kernel

private theorem box12112_29_gram147_run : box12112_29_gram143_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172b2769276768372838163658253828632) = box12112_29_gram147_run0 :=
  box12112_29_gram147_run0_eq

def box12112_29_gram147 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172b2769276768372838163658253828632
private theorem box12112_29_gram147_checked : box12112_29_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram147_run (by decide +kernel)

def box12112_29_gram143 : Tree 12 := .split 3 0x865265326132 2 8 (-154875572790847) box12112_29_gram144 box12112_29_gram147
private theorem box12112_29_gram143_checked : box12112_29_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram143_run box12112_29_gram143_left_eq box12112_29_gram143_right_eq box12112_29_gram144_checked box12112_29_gram147_checked

def box12112_29_gram137 : Tree 12 := .split 8 0x7132b165728391728652653271322130 3 6 (-31478765812536) box12112_29_gram138 box12112_29_gram143
private theorem box12112_29_gram137_checked : box12112_29_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram137_run box12112_29_gram137_left_eq box12112_29_gram137_right_eq box12112_29_gram138_checked box12112_29_gram143_checked

private def box12112_29_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram136_right.bind (run row12112Orientation.signs 24 0x619464916481862161978196918371839362849192716197819692869176768391728152863281327132613251322130))).map Grid.toRows)
private def box12112_29_gram148_run0 : Option (Grid 12) := box12112_29_gram148_run0Rows.map Grid.ofRows
private theorem box12112_29_gram148_run0_eq : (box12112_29_gram136_right.bind (run row12112Orientation.signs 24 0x619464916481862161978196918371839362849192716197819692869176768391728152863281327132613251322130)) = box12112_29_gram148_run0 := by decide +kernel

private theorem box12112_29_gram148_run : box12112_29_gram136_right.bind (run row12112Orientation.signs 24 0x619464916481862161978196918371839362849192716197819692869176768391728152863281327132613251322130) = box12112_29_gram148_run0 :=
  box12112_29_gram148_run0_eq

def box12112_29_gram148 : Tree 12 := .close 24 0x619464916481862161978196918371839362849192716197819692869176768391728152863281327132613251322130
private theorem box12112_29_gram148_checked : box12112_29_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram148_run (by decide +kernel)

def box12112_29_gram136 : Tree 12 := .split 1 0x7283 2 3 (35376218787846) box12112_29_gram137 box12112_29_gram148
private theorem box12112_29_gram136_checked : box12112_29_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram136_run box12112_29_gram136_left_eq box12112_29_gram136_right_eq box12112_29_gram137_checked box12112_29_gram148_checked

private def box12112_29_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram135_right.bind (run row12112Orientation.signs 3 0x816386328652))).map Grid.toRows)
private def box12112_29_gram149_run0 : Option (Grid 12) := box12112_29_gram149_run0Rows.map Grid.ofRows
private theorem box12112_29_gram149_run0_eq : (box12112_29_gram135_right.bind (run row12112Orientation.signs 3 0x816386328652)) = box12112_29_gram149_run0 := by decide +kernel

private theorem box12112_29_gram149_run : box12112_29_gram135_right.bind (run row12112Orientation.signs 3 0x816386328652) = box12112_29_gram149_run0 :=
  box12112_29_gram149_run0_eq

private def box12112_29_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram149_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram149_left : Option (Grid 12) := box12112_29_gram149_leftRows.map Grid.ofRows
private theorem box12112_29_gram149_left_eq : splitChild? row12112Orientation.signs box12112_29_gram149_run0 0 0 2 3 (35376218787846) false = box12112_29_gram149_left := by decide +kernel

private def box12112_29_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram149_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram149_right : Option (Grid 12) := box12112_29_gram149_rightRows.map Grid.ofRows
private theorem box12112_29_gram149_right_eq : splitChild? row12112Orientation.signs box12112_29_gram149_run0 0 0 2 3 (35376218787846) true = box12112_29_gram149_right := by decide +kernel

private def box12112_29_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram149_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532a051a194b263b372b263b1635163b37291725062a0526532713251329286b276768372835382506286326532813261328032603250322130))).map Grid.toRows)
private def box12112_29_gram150_run0 : Option (Grid 12) := box12112_29_gram150_run0Rows.map Grid.ofRows
private theorem box12112_29_gram150_run0_eq : (box12112_29_gram149_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532a051a194b263b372b263b1635163b37291725062a0526532713251329286b276768372835382506286326532813261328032603250322130)) = box12112_29_gram150_run0 := by decide +kernel

private def box12112_29_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram150_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263))).map Grid.toRows)
private def box12112_29_gram150_run32 : Option (Grid 12) := box12112_29_gram150_run32Rows.map Grid.ofRows
private theorem box12112_29_gram150_run32_eq : (box12112_29_gram150_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263)) = box12112_29_gram150_run32 := by decide +kernel

private theorem box12112_29_gram150_run : box12112_29_gram149_left.bind (run row12112Orientation.signs 43 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532a051a194b263b372b263b1635163b37291725062a0526532713251329286b276768372835382506286326532813261328032603250322130) = box12112_29_gram150_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532a051a194b263b372b263b1635163b37291725062a0526532713251329286b276768372835382506286326532813261328032603250322130 box12112_29_gram150_run0_eq (box12112_29_gram150_run32_eq)

def box12112_29_gram150 : Tree 12 := .close 43 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532a051a194b263b372b263b1635163b37291725062a0526532713251329286b276768372835382506286326532813261328032603250322130
private theorem box12112_29_gram150_checked : box12112_29_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram150_run (by decide +kernel)

private def box12112_29_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram149_right.bind (run row12112Orientation.signs 32 0xb432b2414231b4214321b420421042966483b263b063b372b1724081436164804398b263b163b37293628491439192718073b263b37291729362713270329286b2767683728386328132613260322130))).map Grid.toRows)
private def box12112_29_gram151_run0 : Option (Grid 12) := box12112_29_gram151_run0Rows.map Grid.ofRows
private theorem box12112_29_gram151_run0_eq : (box12112_29_gram149_right.bind (run row12112Orientation.signs 32 0xb432b2414231b4214321b420421042966483b263b063b372b1724081436164804398b263b163b37293628491439192718073b263b37291729362713270329286b2767683728386328132613260322130)) = box12112_29_gram151_run0 := by decide +kernel

private def box12112_29_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram151_run0.bind (run row12112Orientation.signs 8 0xb432b2414231b4214321b42042104296))).map Grid.toRows)
private def box12112_29_gram151_run32 : Option (Grid 12) := box12112_29_gram151_run32Rows.map Grid.ofRows
private theorem box12112_29_gram151_run32_eq : (box12112_29_gram151_run0.bind (run row12112Orientation.signs 8 0xb432b2414231b4214321b42042104296)) = box12112_29_gram151_run32 := by decide +kernel

private theorem box12112_29_gram151_run : box12112_29_gram149_right.bind (run row12112Orientation.signs 40 0xb432b2414231b4214321b420421042966483b263b063b372b1724081436164804398b263b163b37293628491439192718073b263b37291729362713270329286b2767683728386328132613260322130) = box12112_29_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb432b2414231b4214321b420421042966483b263b063b372b1724081436164804398b263b163b37293628491439192718073b263b37291729362713270329286b2767683728386328132613260322130 box12112_29_gram151_run0_eq (box12112_29_gram151_run32_eq)

def box12112_29_gram151 : Tree 12 := .close 40 0xb432b2414231b4214321b420421042966483b263b063b372b1724081436164804398b263b163b37293628491439192718073b263b37291729362713270329286b2767683728386328132613260322130
private theorem box12112_29_gram151_checked : box12112_29_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram149_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram151_run (by decide +kernel)

def box12112_29_gram149 : Tree 12 := .split 3 0x816386328652 2 3 (35376218787846) box12112_29_gram150 box12112_29_gram151
private theorem box12112_29_gram149_checked : box12112_29_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram149_run box12112_29_gram149_left_eq box12112_29_gram149_right_eq box12112_29_gram150_checked box12112_29_gram151_checked

def box12112_29_gram135 : Tree 12 := .split 3 0x865265326132 2 8 (-149797387135465) box12112_29_gram136 box12112_29_gram149
private theorem box12112_29_gram135_checked : box12112_29_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram135_run box12112_29_gram135_left_eq box12112_29_gram135_right_eq box12112_29_gram136_checked box12112_29_gram149_checked

def box12112_29_gram121 : Tree 12 := .split 1 0x2130 3 6 (-37352136240708) box12112_29_gram122 box12112_29_gram135
theorem box12112_29_gram121_checked : box12112_29_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram121_run box12112_29_gram121_left_eq box12112_29_gram121_right_eq box12112_29_gram122_checked box12112_29_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
