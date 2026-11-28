module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram125_left.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_31_gram126_run0 : Option (Grid 12) := box12112_31_gram126_run0Rows.map Grid.ofRows
private theorem box12112_31_gram126_run0_eq : (box12112_31_gram125_left.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_31_gram126_run0 := by decide +kernel

private theorem box12112_31_gram126_run : box12112_31_gram125_left.bind (run row12112Orientation.signs 2 0x86736132) = box12112_31_gram126_run0 :=
  box12112_31_gram126_run0_eq

private def box12112_31_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram126_run0 0 0 2 8 (-149451989661431) false).map Grid.toRows)
private def box12112_31_gram126_left : Option (Grid 12) := box12112_31_gram126_leftRows.map Grid.ofRows
private theorem box12112_31_gram126_left_eq : splitChild? row12112Orientation.signs box12112_31_gram126_run0 0 0 2 8 (-149451989661431) false = box12112_31_gram126_left := by decide +kernel

private def box12112_31_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram126_run0 0 0 2 8 (-149451989661431) true).map Grid.toRows)
private def box12112_31_gram126_right : Option (Grid 12) := box12112_31_gram126_rightRows.map Grid.ofRows
private theorem box12112_31_gram126_right_eq : splitChild? row12112Orientation.signs box12112_31_gram126_run0 0 0 2 8 (-149451989661431) true = box12112_31_gram126_right := by decide +kernel

private def box12112_31_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram126_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_31_gram127_run0 : Option (Grid 12) := box12112_31_gram127_run0Rows.map Grid.ofRows
private theorem box12112_31_gram127_run0_eq : (box12112_31_gram126_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_31_gram127_run0 := by decide +kernel

private theorem box12112_31_gram127_run : box12112_31_gram126_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_31_gram127_run0 :=
  box12112_31_gram127_run0_eq

private def box12112_31_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram127_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram127_left : Option (Grid 12) := box12112_31_gram127_leftRows.map Grid.ofRows
private theorem box12112_31_gram127_left_eq : splitChild? row12112Orientation.signs box12112_31_gram127_run0 0 0 2 3 (36331608302049) false = box12112_31_gram127_left := by decide +kernel

private def box12112_31_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram127_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram127_right : Option (Grid 12) := box12112_31_gram127_rightRows.map Grid.ofRows
private theorem box12112_31_gram127_right_eq : splitChild? row12112Orientation.signs box12112_31_gram127_run0 0 0 2 3 (36331608302049) true = box12112_31_gram127_right := by decide +kernel

private def box12112_31_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram127_left.bind (run row12112Orientation.signs 3 0x728391722130))).map Grid.toRows)
private def box12112_31_gram128_run0 : Option (Grid 12) := box12112_31_gram128_run0Rows.map Grid.ofRows
private theorem box12112_31_gram128_run0_eq : (box12112_31_gram127_left.bind (run row12112Orientation.signs 3 0x728391722130)) = box12112_31_gram128_run0 := by decide +kernel

private theorem box12112_31_gram128_run : box12112_31_gram127_left.bind (run row12112Orientation.signs 3 0x728391722130) = box12112_31_gram128_run0 :=
  box12112_31_gram128_run0_eq

private def box12112_31_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram128_run0 0 0 3 6 (-42203518128685) false).map Grid.toRows)
private def box12112_31_gram128_left : Option (Grid 12) := box12112_31_gram128_leftRows.map Grid.ofRows
private theorem box12112_31_gram128_left_eq : splitChild? row12112Orientation.signs box12112_31_gram128_run0 0 0 3 6 (-42203518128685) false = box12112_31_gram128_left := by decide +kernel

private def box12112_31_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram128_run0 0 0 3 6 (-42203518128685) true).map Grid.toRows)
private def box12112_31_gram128_right : Option (Grid 12) := box12112_31_gram128_rightRows.map Grid.ofRows
private theorem box12112_31_gram128_right_eq : splitChild? row12112Orientation.signs box12112_31_gram128_run0 0 0 3 6 (-42203518128685) true = box12112_31_gram128_right := by decide +kernel

private def box12112_31_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram128_left.bind (run row12112Orientation.signs 31 0x4081849090769783408190718163849143916197917693659065b26381639582713270329271619792869176768386737263706350628632653261326032))).map Grid.toRows)
private def box12112_31_gram129_run0 : Option (Grid 12) := box12112_31_gram129_run0Rows.map Grid.ofRows
private theorem box12112_31_gram129_run0_eq : (box12112_31_gram128_left.bind (run row12112Orientation.signs 31 0x4081849090769783408190718163849143916197917693659065b26381639582713270329271619792869176768386737263706350628632653261326032)) = box12112_31_gram129_run0 := by decide +kernel

private theorem box12112_31_gram129_run : box12112_31_gram128_left.bind (run row12112Orientation.signs 31 0x4081849090769783408190718163849143916197917693659065b26381639582713270329271619792869176768386737263706350628632653261326032) = box12112_31_gram129_run0 :=
  box12112_31_gram129_run0_eq

private def box12112_31_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram129_run0 0 0 2 8 (-154350241123550) false).map Grid.toRows)
private def box12112_31_gram129_left : Option (Grid 12) := box12112_31_gram129_leftRows.map Grid.ofRows
private theorem box12112_31_gram129_left_eq : splitChild? row12112Orientation.signs box12112_31_gram129_run0 0 0 2 8 (-154350241123550) false = box12112_31_gram129_left := by decide +kernel

private def box12112_31_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram129_run0 0 0 2 8 (-154350241123550) true).map Grid.toRows)
private def box12112_31_gram129_right : Option (Grid 12) := box12112_31_gram129_rightRows.map Grid.ofRows
private theorem box12112_31_gram129_right_eq : splitChild? row12112Orientation.signs box12112_31_gram129_run0 0 0 2 8 (-154350241123550) true = box12112_31_gram129_right := by decide +kernel

private def box12112_31_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram129_left.bind (run row12112Orientation.signs 32 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194a984978395639263b372a1726532b43271324281a72184909286b376b276a28593659065a1947283426395826582538250828632803264814081927143618490))).map Grid.toRows)
private def box12112_31_gram130_run0 : Option (Grid 12) := box12112_31_gram130_run0Rows.map Grid.ofRows
private theorem box12112_31_gram130_run0_eq : (box12112_31_gram129_left.bind (run row12112Orientation.signs 32 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194a984978395639263b372a1726532b43271324281a72184909286b376b276a28593659065a1947283426395826582538250828632803264814081927143618490)) = box12112_31_gram130_run0 := by decide +kernel

private def box12112_31_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram130_run0.bind (run row12112Orientation.signs 17 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194))).map Grid.toRows)
private def box12112_31_gram130_run32 : Option (Grid 12) := box12112_31_gram130_run32Rows.map Grid.ofRows
private theorem box12112_31_gram130_run32_eq : (box12112_31_gram130_run0.bind (run row12112Orientation.signs 17 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194)) = box12112_31_gram130_run32 := by decide +kernel

private theorem box12112_31_gram130_run : box12112_31_gram129_left.bind (run row12112Orientation.signs 49 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194a984978395639263b372a1726532b43271324281a72184909286b376b276a28593659065a1947283426395826582538250828632803264814081927143618490) = box12112_31_gram130_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194a984978395639263b372a1726532b43271324281a72184909286b376b276a28593659065a1947283426395826582538250828632803264814081927143618490 box12112_31_gram130_run0_eq (box12112_31_gram130_run32_eq)

def box12112_31_gram130 : Tree 12 := .close 49 0x72a4a253a742a3427432a3414231a721432174ba439872984298a3b721979365a194a984978395639263b372a1726532b43271324281a72184909286b376b276a28593659065a1947283426395826582538250828632803264814081927143618490
private theorem box12112_31_gram130_checked : box12112_31_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram130_run (by decide +kernel)

private def box12112_31_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram129_right.bind (run row12112Orientation.signs 8 0x32969286936592839582658286329271))).map Grid.toRows)
private def box12112_31_gram131_run0 : Option (Grid 12) := box12112_31_gram131_run0Rows.map Grid.ofRows
private theorem box12112_31_gram131_run0_eq : (box12112_31_gram129_right.bind (run row12112Orientation.signs 8 0x32969286936592839582658286329271)) = box12112_31_gram131_run0 := by decide +kernel

private theorem box12112_31_gram131_run : box12112_31_gram129_right.bind (run row12112Orientation.signs 8 0x32969286936592839582658286329271) = box12112_31_gram131_run0 :=
  box12112_31_gram131_run0_eq

def box12112_31_gram131 : Tree 12 := .close 8 0x32969286936592839582658286329271
private theorem box12112_31_gram131_checked : box12112_31_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram131_run (by decide +kernel)

def box12112_31_gram129 : Tree 12 := .split 31 0x4081849090769783408190718163849143916197917693659065b26381639582713270329271619792869176768386737263706350628632653261326032 2 8 (-154350241123550) box12112_31_gram130 box12112_31_gram131
private theorem box12112_31_gram129_checked : box12112_31_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram129_run box12112_31_gram129_left_eq box12112_31_gram129_right_eq box12112_31_gram130_checked box12112_31_gram131_checked

private def box12112_31_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram128_right.bind (run row12112Orientation.signs 13 0x9783936595829271619792869176768386735062653261326032))).map Grid.toRows)
private def box12112_31_gram132_run0 : Option (Grid 12) := box12112_31_gram132_run0Rows.map Grid.ofRows
private theorem box12112_31_gram132_run0_eq : (box12112_31_gram128_right.bind (run row12112Orientation.signs 13 0x9783936595829271619792869176768386735062653261326032)) = box12112_31_gram132_run0 := by decide +kernel

private theorem box12112_31_gram132_run : box12112_31_gram128_right.bind (run row12112Orientation.signs 13 0x9783936595829271619792869176768386735062653261326032) = box12112_31_gram132_run0 :=
  box12112_31_gram132_run0_eq

private def box12112_31_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram132_run0 0 0 2 8 (-154350241123550) false).map Grid.toRows)
private def box12112_31_gram132_left : Option (Grid 12) := box12112_31_gram132_leftRows.map Grid.ofRows
private theorem box12112_31_gram132_left_eq : splitChild? row12112Orientation.signs box12112_31_gram132_run0 0 0 2 8 (-154350241123550) false = box12112_31_gram132_left := by decide +kernel

private def box12112_31_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram132_run0 0 0 2 8 (-154350241123550) true).map Grid.toRows)
private def box12112_31_gram132_right : Option (Grid 12) := box12112_31_gram132_rightRows.map Grid.ofRows
private theorem box12112_31_gram132_right_eq : splitChild? row12112Orientation.signs box12112_31_gram132_run0 0 0 2 8 (-154350241123550) true = box12112_31_gram132_right := by decide +kernel

private def box12112_31_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram132_left.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b2638163216395827582b37240819271907140316532713270328491439161979286b376b2769176a28572859365906576837583728375638163958265825382508286328032))).map Grid.toRows)
private def box12112_31_gram133_run0 : Option (Grid 12) := box12112_31_gram133_run0Rows.map Grid.ofRows
private theorem box12112_31_gram133_run0_eq : (box12112_31_gram132_left.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b2638163216395827582b37240819271907140316532713270328491439161979286b376b2769176a28572859365906576837583728375638163958265825382508286328032)) = box12112_31_gram133_run0 := by decide +kernel

private def box12112_31_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram133_run0.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b26381632163))).map Grid.toRows)
private def box12112_31_gram133_run32 : Option (Grid 12) := box12112_31_gram133_run32Rows.map Grid.ofRows
private theorem box12112_31_gram133_run32_eq : (box12112_31_gram133_run0.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b26381632163)) = box12112_31_gram133_run32 := by decide +kernel

private def box12112_31_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram133_run32.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b26342632163))).map Grid.toRows)
private def box12112_31_gram133_run64 : Option (Grid 12) := box12112_31_gram133_run64Rows.map Grid.ofRows
private theorem box12112_31_gram133_run64_eq : (box12112_31_gram133_run32.bind (run row12112Orientation.signs 32 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b26342632163)) = box12112_31_gram133_run64 := by decide +kernel

private def box12112_31_gram133_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram133_run64.bind (run row12112Orientation.signs 24 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341))).map Grid.toRows)
private def box12112_31_gram133_run96 : Option (Grid 12) := box12112_31_gram133_run96Rows.map Grid.ofRows
private theorem box12112_31_gram133_run96_eq : (box12112_31_gram133_run64.bind (run row12112Orientation.signs 24 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341)) = box12112_31_gram133_run96 := by decide +kernel

private theorem box12112_31_gram133_run : box12112_31_gram132_left.bind (run row12112Orientation.signs 120 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b2638163216395827582b37240819271907140316532713270328491439161979286b376b2769176a28572859365906576837583728375638163958265825382508286328032) = box12112_31_gram133_run96 :=
  run_from_eq row12112Orientation.signs 32 88 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b2638163216395827582b37240819271907140316532713270328491439161979286b376b2769176a28572859365906576837583728375638163958265825382508286328032 box12112_31_gram133_run0_eq (run_from_eq row12112Orientation.signs 32 56 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b26381632163 box12112_31_gram133_run32_eq (run_from_eq row12112Orientation.signs 32 24 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b26342632163 box12112_31_gram133_run64_eq (box12112_31_gram133_run96_eq)))

def box12112_31_gram133 : Tree 12 := .close 120 0x9174916464a3a653a64374a243a2a372a342a7327432643242a3a653a253a372a342a253a321a194a984a253a132a341432184902163a1324398a3b761979176a194a984978342632163a253b3729071a34164314231a72184904398a3b76197917693659065a194a984b263426321639582b37240819271907143616031849061979176906597837483b2638163b3727132703264814081907160318490619791767285936590659783b2638163216395827582b37240819271907140316532713270328491439161979286b376b2769176a28572859365906576837583728375638163958265825382508286328032
private theorem box12112_31_gram133_checked : box12112_31_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram133_run (by decide +kernel)

private def box12112_31_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram132_right.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b432648143618490648043104210439861979783b2638163b37291728491408190316197936590659783b2636532813271328491907195869286b3769176936576837283816365825382508286328032))).map Grid.toRows)
private def box12112_31_gram134_run0 : Option (Grid 12) := box12112_31_gram134_run0Rows.map Grid.ofRows
private theorem box12112_31_gram134_run0_eq : (box12112_31_gram132_right.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b432648143618490648043104210439861979783b2638163b37291728491408190316197936590659783b2636532813271328491907195869286b3769176936576837283816365825382508286328032)) = box12112_31_gram134_run0 := by decide +kernel

private def box12112_31_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram134_run0.bind (run row12112Orientation.signs 13 0x54bab563b4635463b372b4326481436184906480431042104398))).map Grid.toRows)
private def box12112_31_gram134_run32 : Option (Grid 12) := box12112_31_gram134_run32Rows.map Grid.ofRows
private theorem box12112_31_gram134_run32_eq : (box12112_31_gram134_run0.bind (run row12112Orientation.signs 13 0x54bab563b4635463b372b4326481436184906480431042104398)) = box12112_31_gram134_run32 := by decide +kernel

private theorem box12112_31_gram134_run : box12112_31_gram132_right.bind (run row12112Orientation.signs 45 0x54bab563b4635463b372b432648143618490648043104210439861979783b2638163b37291728491408190316197936590659783b2636532813271328491907195869286b3769176936576837283816365825382508286328032) = box12112_31_gram134_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x54bab563b4635463b372b432648143618490648043104210439861979783b2638163b37291728491408190316197936590659783b2636532813271328491907195869286b3769176936576837283816365825382508286328032 box12112_31_gram134_run0_eq (box12112_31_gram134_run32_eq)

def box12112_31_gram134 : Tree 12 := .close 45 0x54bab563b4635463b372b432648143618490648043104210439861979783b2638163b37291728491408190316197936590659783b2636532813271328491907195869286b3769176936576837283816365825382508286328032
private theorem box12112_31_gram134_checked : box12112_31_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram134_run (by decide +kernel)

def box12112_31_gram132 : Tree 12 := .split 13 0x9783936595829271619792869176768386735062653261326032 2 8 (-154350241123550) box12112_31_gram133 box12112_31_gram134
private theorem box12112_31_gram132_checked : box12112_31_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram128_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram132_run box12112_31_gram132_left_eq box12112_31_gram132_right_eq box12112_31_gram133_checked box12112_31_gram134_checked

def box12112_31_gram128 : Tree 12 := .split 3 0x728391722130 3 6 (-42203518128685) box12112_31_gram129 box12112_31_gram132
private theorem box12112_31_gram128_checked : box12112_31_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram127_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram128_run box12112_31_gram128_left_eq box12112_31_gram128_right_eq box12112_31_gram129_checked box12112_31_gram132_checked

private def box12112_31_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram127_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130))).map Grid.toRows)
private def box12112_31_gram135_run0 : Option (Grid 12) := box12112_31_gram135_run0Rows.map Grid.ofRows
private theorem box12112_31_gram135_run0_eq : (box12112_31_gram127_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130)) = box12112_31_gram135_run0 := by decide +kernel

private theorem box12112_31_gram135_run : box12112_31_gram127_right.bind (run row12112Orientation.signs 7 0x6321619776839172863271322130) = box12112_31_gram135_run0 :=
  box12112_31_gram135_run0_eq

def box12112_31_gram135 : Tree 12 := .close 7 0x6321619776839172863271322130
private theorem box12112_31_gram135_checked : box12112_31_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram135_run (by decide +kernel)

def box12112_31_gram127 : Tree 12 := .split 3 0x928672838632 2 3 (36331608302049) box12112_31_gram128 box12112_31_gram135
private theorem box12112_31_gram127_checked : box12112_31_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram126_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram127_run box12112_31_gram127_left_eq box12112_31_gram127_right_eq box12112_31_gram128_checked box12112_31_gram135_checked

private def box12112_31_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram126_right.bind (run row12112Orientation.signs 4 0x9286728381638632))).map Grid.toRows)
private def box12112_31_gram136_run0 : Option (Grid 12) := box12112_31_gram136_run0Rows.map Grid.ofRows
private theorem box12112_31_gram136_run0_eq : (box12112_31_gram126_right.bind (run row12112Orientation.signs 4 0x9286728381638632)) = box12112_31_gram136_run0 := by decide +kernel

private theorem box12112_31_gram136_run : box12112_31_gram126_right.bind (run row12112Orientation.signs 4 0x9286728381638632) = box12112_31_gram136_run0 :=
  box12112_31_gram136_run0_eq

private def box12112_31_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram136_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram136_left : Option (Grid 12) := box12112_31_gram136_leftRows.map Grid.ofRows
private theorem box12112_31_gram136_left_eq : splitChild? row12112Orientation.signs box12112_31_gram136_run0 0 0 2 3 (36331608302049) false = box12112_31_gram136_left := by decide +kernel

private def box12112_31_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram136_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram136_right : Option (Grid 12) := box12112_31_gram136_rightRows.map Grid.ofRows
private theorem box12112_31_gram136_right_eq : splitChild? row12112Orientation.signs box12112_31_gram136_run0 0 0 2 3 (36331608302049) true = box12112_31_gram136_right := by decide +kernel

private def box12112_31_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram136_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372b263b3729362a05292838073b263b1635163b3725062653271325132703292719286b27693657683728395826582538286328132713261326032503292712130))).map Grid.toRows)
private def box12112_31_gram137_run0 : Option (Grid 12) := box12112_31_gram137_run0Rows.map Grid.ofRows
private theorem box12112_31_gram137_run0_eq : (box12112_31_gram136_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372b263b3729362a05292838073b263b1635163b3725062653271325132703292719286b27693657683728395826582538286328132713261326032503292712130)) = box12112_31_gram137_run0 := by decide +kernel

private def box12112_31_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram137_run0.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372))).map Grid.toRows)
private def box12112_31_gram137_run32 : Option (Grid 12) := box12112_31_gram137_run32Rows.map Grid.ofRows
private theorem box12112_31_gram137_run32_eq : (box12112_31_gram137_run0.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372)) = box12112_31_gram137_run32 := by decide +kernel

private def box12112_31_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram137_run32.bind (run row12112Orientation.signs 10 0x5031502151baa1b8a8b5b1a5b832b532b13251ba))).map Grid.toRows)
private def box12112_31_gram137_run64 : Option (Grid 12) := box12112_31_gram137_run64Rows.map Grid.ofRows
private theorem box12112_31_gram137_run64_eq : (box12112_31_gram137_run32.bind (run row12112Orientation.signs 10 0x5031502151baa1b8a8b5b1a5b832b532b13251ba)) = box12112_31_gram137_run64 := by decide +kernel

private theorem box12112_31_gram137_run : box12112_31_gram136_left.bind (run row12112Orientation.signs 74 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372b263b3729362a05292838073b263b1635163b3725062653271325132703292719286b27693657683728395826582538286328132713261326032503292712130) = box12112_31_gram137_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372b263b3729362a05292838073b263b1635163b3725062653271325132703292719286b27693657683728395826582538286328132713261326032503292712130 box12112_31_gram137_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372 box12112_31_gram137_run32_eq (box12112_31_gram137_run64_eq))

def box12112_31_gram137 : Tree 12 := .close 74 0x5031502151baa1b8a8b5b1a5b832b532b13251bab1a5b263b372b532a18051baa0b8a8b5b1a5b263b063b372b832b532b132a051a180a0b8a8b5b263b063b372b832b532a051a194b263b37291729783b263b372b263b3729362a05292838073b263b1635163b3725062653271325132703292719286b27693657683728395826582538286328132713261326032503292712130
private theorem box12112_31_gram137_checked : box12112_31_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram137_run (by decide +kernel)

private def box12112_31_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram136_right.bind (run row12112Orientation.signs 26 0x94616431432143984296619464839362849192714361619791727632439192869176768372839172936286328132713261322130))).map Grid.toRows)
private def box12112_31_gram138_run0 : Option (Grid 12) := box12112_31_gram138_run0Rows.map Grid.ofRows
private theorem box12112_31_gram138_run0_eq : (box12112_31_gram136_right.bind (run row12112Orientation.signs 26 0x94616431432143984296619464839362849192714361619791727632439192869176768372839172936286328132713261322130)) = box12112_31_gram138_run0 := by decide +kernel

private theorem box12112_31_gram138_run : box12112_31_gram136_right.bind (run row12112Orientation.signs 26 0x94616431432143984296619464839362849192714361619791727632439192869176768372839172936286328132713261322130) = box12112_31_gram138_run0 :=
  box12112_31_gram138_run0_eq

def box12112_31_gram138 : Tree 12 := .close 26 0x94616431432143984296619464839362849192714361619791727632439192869176768372839172936286328132713261322130
private theorem box12112_31_gram138_checked : box12112_31_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram138_run (by decide +kernel)

def box12112_31_gram136 : Tree 12 := .split 4 0x9286728381638632 2 3 (36331608302049) box12112_31_gram137 box12112_31_gram138
private theorem box12112_31_gram136_checked : box12112_31_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram126_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram136_run box12112_31_gram136_left_eq box12112_31_gram136_right_eq box12112_31_gram137_checked box12112_31_gram138_checked

def box12112_31_gram126 : Tree 12 := .split 2 0x86736132 2 8 (-149451989661431) box12112_31_gram127 box12112_31_gram136
theorem box12112_31_gram126_checked : box12112_31_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram126_run box12112_31_gram126_left_eq box12112_31_gram126_right_eq box12112_31_gram127_checked box12112_31_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
