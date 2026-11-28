module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram125_left.bind (run row12112Orientation.signs 8 0x86737563726351635162763265326132))).map Grid.toRows)
private def box12112_11_gram126_run0 : Option (Grid 12) := box12112_11_gram126_run0Rows.map Grid.ofRows
private theorem box12112_11_gram126_run0_eq : (box12112_11_gram125_left.bind (run row12112Orientation.signs 8 0x86737563726351635162763265326132)) = box12112_11_gram126_run0 := by decide +kernel

private theorem box12112_11_gram126_run : box12112_11_gram125_left.bind (run row12112Orientation.signs 8 0x86737563726351635162763265326132) = box12112_11_gram126_run0 :=
  box12112_11_gram126_run0_eq

private def box12112_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram126_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram126_left : Option (Grid 12) := box12112_11_gram126_leftRows.map Grid.ofRows
private theorem box12112_11_gram126_left_eq : splitChild? row12112Orientation.signs box12112_11_gram126_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram126_left := by decide +kernel

private def box12112_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram126_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram126_right : Option (Grid 12) := box12112_11_gram126_rightRows.map Grid.ofRows
private theorem box12112_11_gram126_right_eq : splitChild? row12112Orientation.signs box12112_11_gram126_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram126_right := by decide +kernel

private def box12112_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram126_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram127_run0 : Option (Grid 12) := box12112_11_gram127_run0Rows.map Grid.ofRows
private theorem box12112_11_gram127_run0_eq : (box12112_11_gram126_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram127_run0 := by decide +kernel

private theorem box12112_11_gram127_run : box12112_11_gram126_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram127_run0 :=
  box12112_11_gram127_run0_eq

def box12112_11_gram127 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram127_checked : box12112_11_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram127_run (by decide +kernel)

private def box12112_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram126_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_11_gram128_run0 : Option (Grid 12) := box12112_11_gram128_run0Rows.map Grid.ofRows
private theorem box12112_11_gram128_run0_eq : (box12112_11_gram126_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_11_gram128_run0 := by decide +kernel

private theorem box12112_11_gram128_run : box12112_11_gram126_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_11_gram128_run0 :=
  box12112_11_gram128_run0_eq

private def box12112_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram128_run0 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram128_left : Option (Grid 12) := box12112_11_gram128_leftRows.map Grid.ofRows
private theorem box12112_11_gram128_left_eq : splitChild? row12112Orientation.signs box12112_11_gram128_run0 0 0 2 3 (33659454462044) false = box12112_11_gram128_left := by decide +kernel

private def box12112_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram128_run0 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram128_right : Option (Grid 12) := box12112_11_gram128_rightRows.map Grid.ofRows
private theorem box12112_11_gram128_right_eq : splitChild? row12112Orientation.signs box12112_11_gram128_run0 0 0 2 3 (33659454462044) true = box12112_11_gram128_right := by decide +kernel

private def box12112_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130))).map Grid.toRows)
private def box12112_11_gram129_run0 : Option (Grid 12) := box12112_11_gram129_run0Rows.map Grid.ofRows
private theorem box12112_11_gram129_run0_eq : (box12112_11_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130)) = box12112_11_gram129_run0 := by decide +kernel

private theorem box12112_11_gram129_run : box12112_11_gram128_left.bind (run row12112Orientation.signs 6 0x927172857532728386322130) = box12112_11_gram129_run0 :=
  box12112_11_gram129_run0_eq

private def box12112_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram129_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram129_left : Option (Grid 12) := box12112_11_gram129_leftRows.map Grid.ofRows
private theorem box12112_11_gram129_left_eq : splitChild? row12112Orientation.signs box12112_11_gram129_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram129_left := by decide +kernel

private def box12112_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram129_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram129_right : Option (Grid 12) := box12112_11_gram129_rightRows.map Grid.ofRows
private theorem box12112_11_gram129_right_eq : splitChild? row12112Orientation.signs box12112_11_gram129_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram129_right := by decide +kernel

private def box12112_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram129_left.bind (run row12112Orientation.signs 5 0x93628632653261326032))).map Grid.toRows)
private def box12112_11_gram130_run0 : Option (Grid 12) := box12112_11_gram130_run0Rows.map Grid.ofRows
private theorem box12112_11_gram130_run0_eq : (box12112_11_gram129_left.bind (run row12112Orientation.signs 5 0x93628632653261326032)) = box12112_11_gram130_run0 := by decide +kernel

private theorem box12112_11_gram130_run : box12112_11_gram129_left.bind (run row12112Orientation.signs 5 0x93628632653261326032) = box12112_11_gram130_run0 :=
  box12112_11_gram130_run0_eq

private def box12112_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram130_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram130_left : Option (Grid 12) := box12112_11_gram130_leftRows.map Grid.ofRows
private theorem box12112_11_gram130_left_eq : splitChild? row12112Orientation.signs box12112_11_gram130_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram130_left := by decide +kernel

private def box12112_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram130_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram130_right : Option (Grid 12) := box12112_11_gram130_rightRows.map Grid.ofRows
private theorem box12112_11_gram130_right_eq : splitChild? row12112Orientation.signs box12112_11_gram130_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram130_right := by decide +kernel

private def box12112_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram130_left.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a87593659065819397832163958275327132703243919271a72161979176769572859365a19495827532653271329271928691767285768375837283918353828652863281328032))).map Grid.toRows)
private def box12112_11_gram131_run0 : Option (Grid 12) := box12112_11_gram131_run0Rows.map Grid.ofRows
private theorem box12112_11_gram131_run0_eq : (box12112_11_gram130_left.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a87593659065819397832163958275327132703243919271a72161979176769572859365a19495827532653271329271928691767285768375837283918353828652863281328032)) = box12112_11_gram131_run0 := by decide +kernel

private def box12112_11_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram131_run0.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a875936590658193))).map Grid.toRows)
private def box12112_11_gram131_run32 : Option (Grid 12) := box12112_11_gram131_run32Rows.map Grid.ofRows
private theorem box12112_11_gram131_run32_eq : (box12112_11_gram131_run0.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a875936590658193)) = box12112_11_gram131_run32 := by decide +kernel

private def box12112_11_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram131_run32.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b376))).map Grid.toRows)
private def box12112_11_gram131_run64 : Option (Grid 12) := box12112_11_gram131_run64Rows.map Grid.ofRows
private theorem box12112_11_gram131_run64_eq : (box12112_11_gram131_run32.bind (run row12112Orientation.signs 32 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b376)) = box12112_11_gram131_run64 := by decide +kernel

private def box12112_11_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram131_run64.bind (run row12112Orientation.signs 16 0x7432432174ba72a474834263a253a342b4326432a251a3414231a72143218490))).map Grid.toRows)
private def box12112_11_gram131_run96 : Option (Grid 12) := box12112_11_gram131_run96Rows.map Grid.ofRows
private theorem box12112_11_gram131_run96_eq : (box12112_11_gram131_run64.bind (run row12112Orientation.signs 16 0x7432432174ba72a474834263a253a342b4326432a251a3414231a72143218490)) = box12112_11_gram131_run96 := by decide +kernel

private theorem box12112_11_gram131_run : box12112_11_gram130_left.bind (run row12112Orientation.signs 112 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a87593659065819397832163958275327132703243919271a72161979176769572859365a19495827532653271329271928691767285768375837283918353828652863281328032) = box12112_11_gram131_run96 :=
  run_from_eq row12112Orientation.signs 32 80 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a87593659065819397832163958275327132703243919271a72161979176769572859365a19495827532653271329271928691767285768375837283918353828652863281328032 box12112_11_gram131_run0_eq (run_from_eq row12112Orientation.signs 32 48 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a875936590658193 box12112_11_gram131_run32_eq (run_from_eq row12112Orientation.signs 32 16 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b376 box12112_11_gram131_run64_eq (box12112_11_gram131_run96_eq)))

def box12112_11_gram131 : Tree 12 := .close 112 0x7432432174ba72a474834263a253a342b4326432a251a3414231a721432184904398a3b79365a194b263426351632163a2539582b372a1729062713264814081927190714361a251a941a341a7218490648042104398a3b7619781969286b37691767695936597838673b263516321639582b372a172906281327132849143919271907160314031a72143986197819691767695a2857285a87593659065819397832163958275327132703243919271a72161979176769572859365a19495827532653271329271928691767285768375837283918353828652863281328032
private theorem box12112_11_gram131_checked : box12112_11_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram131_run (by decide +kernel)

private def box12112_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram130_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652))).map Grid.toRows)
private def box12112_11_gram132_run0 : Option (Grid 12) := box12112_11_gram132_run0Rows.map Grid.ofRows
private theorem box12112_11_gram132_run0_eq : (box12112_11_gram130_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652)) = box12112_11_gram132_run0 := by decide +kernel

private theorem box12112_11_gram132_run : box12112_11_gram130_right.bind (run row12112Orientation.signs 6 0x728575329286728550828652) = box12112_11_gram132_run0 :=
  box12112_11_gram132_run0_eq

private def box12112_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram132_run0 0 0 2 3 (26591521590780) false).map Grid.toRows)
private def box12112_11_gram132_left : Option (Grid 12) := box12112_11_gram132_leftRows.map Grid.ofRows
private theorem box12112_11_gram132_left_eq : splitChild? row12112Orientation.signs box12112_11_gram132_run0 0 0 2 3 (26591521590780) false = box12112_11_gram132_left := by decide +kernel

private def box12112_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram132_run0 0 0 2 3 (26591521590780) true).map Grid.toRows)
private def box12112_11_gram132_right : Option (Grid 12) := box12112_11_gram132_rightRows.map Grid.ofRows
private theorem box12112_11_gram132_right_eq : splitChild? row12112Orientation.signs box12112_11_gram132_run0 0 0 2 3 (26591521590780) true = box12112_11_gram132_right := by decide +kernel

private def box12112_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram132_left.bind (run row12112Orientation.signs 13 0x7132b37672857632753242107285b16572839172863275322130))).map Grid.toRows)
private def box12112_11_gram133_run0 : Option (Grid 12) := box12112_11_gram133_run0Rows.map Grid.ofRows
private theorem box12112_11_gram133_run0_eq : (box12112_11_gram132_left.bind (run row12112Orientation.signs 13 0x7132b37672857632753242107285b16572839172863275322130)) = box12112_11_gram133_run0 := by decide +kernel

private theorem box12112_11_gram133_run : box12112_11_gram132_left.bind (run row12112Orientation.signs 13 0x7132b37672857632753242107285b16572839172863275322130) = box12112_11_gram133_run0 :=
  box12112_11_gram133_run0_eq

private def box12112_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram133_run0 0 0 3 6 (-28147749512117) false).map Grid.toRows)
private def box12112_11_gram133_left : Option (Grid 12) := box12112_11_gram133_leftRows.map Grid.ofRows
private theorem box12112_11_gram133_left_eq : splitChild? row12112Orientation.signs box12112_11_gram133_run0 0 0 3 6 (-28147749512117) false = box12112_11_gram133_left := by decide +kernel

private def box12112_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram133_run0 0 0 3 6 (-28147749512117) true).map Grid.toRows)
private def box12112_11_gram133_right : Option (Grid 12) := box12112_11_gram133_rightRows.map Grid.ofRows
private theorem box12112_11_gram133_right_eq : splitChild? row12112Orientation.signs box12112_11_gram133_run0 0 0 3 6 (-28147749512117) true = box12112_11_gram133_right := by decide +kernel

private def box12112_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram133_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b1638163b372b361b1a5b563b2635163b372b13261979783b263b3729365b2639582b372a194b2639286b37691768632763265326132))).map Grid.toRows)
private def box12112_11_gram134_run0 : Option (Grid 12) := box12112_11_gram134_run0Rows.map Grid.ofRows
private theorem box12112_11_gram134_run0_eq : (box12112_11_gram133_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b1638163b372b361b1a5b563b2635163b372b13261979783b263b3729365b2639582b372a194b2639286b37691768632763265326132)) = box12112_11_gram134_run0 := by decide +kernel

private def box12112_11_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram134_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_11_gram134_run32 : Option (Grid 12) := box12112_11_gram134_run32Rows.map Grid.ofRows
private theorem box12112_11_gram134_run32_eq : (box12112_11_gram134_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_11_gram134_run32 := by decide +kernel

private theorem box12112_11_gram134_run : box12112_11_gram133_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a5b873b563b1638163b372b361b1a5b563b2635163b372b13261979783b263b3729365b2639582b372a194b2639286b37691768632763265326132) = box12112_11_gram134_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a5b873b563b1638163b372b361b1a5b563b2635163b372b13261979783b263b3729365b2639582b372a194b2639286b37691768632763265326132 box12112_11_gram134_run0_eq (box12112_11_gram134_run32_eq)

def box12112_11_gram134 : Tree 12 := .close 33 0x51baa1b8a8b5b1a5b873b563b1638163b372b361b1a5b563b2635163b372b13261979783b263b3729365b2639582b372a194b2639286b37691768632763265326132
private theorem box12112_11_gram134_checked : box12112_11_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram134_run (by decide +kernel)

private def box12112_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram133_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5a285a194b563b263b372b432b1324251405154ba9176a8b59783b863b563b263b3729365b2639582b372b263b372927192867683b26351635062865265326132))).map Grid.toRows)
private def box12112_11_gram135_run0 : Option (Grid 12) := box12112_11_gram135_run0Rows.map Grid.ofRows
private theorem box12112_11_gram135_run0_eq : (box12112_11_gram133_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5a285a194b563b263b372b432b1324251405154ba9176a8b59783b863b563b263b3729365b2639582b372b263b372927192867683b26351635062865265326132)) = box12112_11_gram135_run0 := by decide +kernel

private def box12112_11_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram135_run0.bind (run row12112Orientation.signs 11 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5))).map Grid.toRows)
private def box12112_11_gram135_run32 : Option (Grid 12) := box12112_11_gram135_run32Rows.map Grid.ofRows
private theorem box12112_11_gram135_run32_eq : (box12112_11_gram135_run0.bind (run row12112Orientation.signs 11 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5)) = box12112_11_gram135_run32 := by decide +kernel

private theorem box12112_11_gram135_run : box12112_11_gram133_right.bind (run row12112Orientation.signs 43 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5a285a194b563b263b372b432b1324251405154ba9176a8b59783b863b563b263b3729365b2639582b372b263b372927192867683b26351635062865265326132) = box12112_11_gram135_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5a285a194b563b263b372b432b1324251405154ba9176a8b59783b863b563b263b3729365b2639582b372b263b372927192867683b26351635062865265326132 box12112_11_gram135_run0_eq (box12112_11_gram135_run32_eq)

def box12112_11_gram135 : Tree 12 := .close 43 0xb1a4a152b432b132a2b142b14251431054ba51bab1a5a285a194b563b263b372b432b1324251405154ba9176a8b59783b863b563b263b3729365b2639582b372b263b372927192867683b26351635062865265326132
private theorem box12112_11_gram135_checked : box12112_11_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram135_run (by decide +kernel)

def box12112_11_gram133 : Tree 12 := .split 13 0x7132b37672857632753242107285b16572839172863275322130 3 6 (-28147749512117) box12112_11_gram134 box12112_11_gram135
private theorem box12112_11_gram133_checked : box12112_11_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram133_run box12112_11_gram133_left_eq box12112_11_gram133_right_eq box12112_11_gram134_checked box12112_11_gram135_checked

private def box12112_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram132_right.bind (run row12112Orientation.signs 16 0x6032326160316321619797837683918393628632763281327132613292712130))).map Grid.toRows)
private def box12112_11_gram136_run0 : Option (Grid 12) := box12112_11_gram136_run0Rows.map Grid.ofRows
private theorem box12112_11_gram136_run0_eq : (box12112_11_gram132_right.bind (run row12112Orientation.signs 16 0x6032326160316321619797837683918393628632763281327132613292712130)) = box12112_11_gram136_run0 := by decide +kernel

private theorem box12112_11_gram136_run : box12112_11_gram132_right.bind (run row12112Orientation.signs 16 0x6032326160316321619797837683918393628632763281327132613292712130) = box12112_11_gram136_run0 :=
  box12112_11_gram136_run0_eq

def box12112_11_gram136 : Tree 12 := .close 16 0x6032326160316321619797837683918393628632763281327132613292712130
private theorem box12112_11_gram136_checked : box12112_11_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram136_run (by decide +kernel)

def box12112_11_gram132 : Tree 12 := .split 6 0x728575329286728550828652 2 3 (26591521590780) box12112_11_gram133 box12112_11_gram136
private theorem box12112_11_gram132_checked : box12112_11_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram132_run box12112_11_gram132_left_eq box12112_11_gram132_right_eq box12112_11_gram133_checked box12112_11_gram136_checked

def box12112_11_gram130 : Tree 12 := .split 5 0x93628632653261326032 2 8 (-171039327981249) box12112_11_gram131 box12112_11_gram132
private theorem box12112_11_gram130_checked : box12112_11_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram130_run box12112_11_gram130_left_eq box12112_11_gram130_right_eq box12112_11_gram131_checked box12112_11_gram132_checked

private def box12112_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram129_right.bind (run row12112Orientation.signs 3 0x763265326132))).map Grid.toRows)
private def box12112_11_gram137_run0 : Option (Grid 12) := box12112_11_gram137_run0Rows.map Grid.ofRows
private theorem box12112_11_gram137_run0_eq : (box12112_11_gram129_right.bind (run row12112Orientation.signs 3 0x763265326132)) = box12112_11_gram137_run0 := by decide +kernel

private theorem box12112_11_gram137_run : box12112_11_gram129_right.bind (run row12112Orientation.signs 3 0x763265326132) = box12112_11_gram137_run0 :=
  box12112_11_gram137_run0_eq

private def box12112_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram137_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram137_left : Option (Grid 12) := box12112_11_gram137_leftRows.map Grid.ofRows
private theorem box12112_11_gram137_left_eq : splitChild? row12112Orientation.signs box12112_11_gram137_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram137_left := by decide +kernel

private def box12112_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram137_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram137_right : Option (Grid 12) := box12112_11_gram137_rightRows.map Grid.ofRows
private theorem box12112_11_gram137_right_eq : splitChild? row12112Orientation.signs box12112_11_gram137_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram137_right := by decide +kernel

private def box12112_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b3727285a1949183b263b3727632753272859365b2639582753271329271b38792867285b165b86375638653b37265327132b3767285768375837283538286328132))).map Grid.toRows)
private def box12112_11_gram138_run0 : Option (Grid 12) := box12112_11_gram138_run0Rows.map Grid.ofRows
private theorem box12112_11_gram138_run0_eq : (box12112_11_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b3727285a1949183b263b3727632753272859365b2639582753271329271b38792867285b165b86375638653b37265327132b3767285768375837283538286328132)) = box12112_11_gram138_run0 := by decide +kernel

private def box12112_11_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram138_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b372))).map Grid.toRows)
private def box12112_11_gram138_run32 : Option (Grid 12) := box12112_11_gram138_run32Rows.map Grid.ofRows
private theorem box12112_11_gram138_run32_eq : (box12112_11_gram138_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b372)) = box12112_11_gram138_run32 := by decide +kernel

private theorem box12112_11_gram138_run : box12112_11_gram137_left.bind (run row12112Orientation.signs 64 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b3727285a1949183b263b3727632753272859365b2639582753271329271b38792867285b165b86375638653b37265327132b3767285768375837283538286328132) = box12112_11_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b3727285a1949183b263b3727632753272859365b2639582753271329271b38792867285b165b86375638653b37265327132b3767285768375837283538286328132 box12112_11_gram138_run0_eq (box12112_11_gram138_run32_eq)

def box12112_11_gram138 : Tree 12 := .close 64 0x51baa1b7b1a5b563b372a172b132a72151bab1a5b563b263b1635163b372a172b1327132a721a285a875b2632163b372a172a72161979783b263b372b263b3727285a1949183b263b3727632753272859365b2639582753271329271b38792867285b165b86375638653b37265327132b3767285768375837283538286328132
private theorem box12112_11_gram138_checked : box12112_11_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram138_run (by decide +kernel)

private def box12112_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram137_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652))).map Grid.toRows)
private def box12112_11_gram139_run0 : Option (Grid 12) := box12112_11_gram139_run0Rows.map Grid.ofRows
private theorem box12112_11_gram139_run0_eq : (box12112_11_gram137_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652)) = box12112_11_gram139_run0 := by decide +kernel

private theorem box12112_11_gram139_run : box12112_11_gram137_right.bind (run row12112Orientation.signs 9 0xb37676327285753292867285768350828652) = box12112_11_gram139_run0 :=
  box12112_11_gram139_run0_eq

private def box12112_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram139_run0 0 0 2 3 (26591521590780) false).map Grid.toRows)
private def box12112_11_gram139_left : Option (Grid 12) := box12112_11_gram139_leftRows.map Grid.ofRows
private theorem box12112_11_gram139_left_eq : splitChild? row12112Orientation.signs box12112_11_gram139_run0 0 0 2 3 (26591521590780) false = box12112_11_gram139_left := by decide +kernel

private def box12112_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram139_run0 0 0 2 3 (26591521590780) true).map Grid.toRows)
private def box12112_11_gram139_right : Option (Grid 12) := box12112_11_gram139_rightRows.map Grid.ofRows
private theorem box12112_11_gram139_right_eq : splitChild? row12112Orientation.signs box12112_11_gram139_run0 0 0 2 3 (26591521590780) true = box12112_11_gram139_right := by decide +kernel

private def box12112_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram139_left.bind (run row12112Orientation.signs 32 0x917491646154645374b2b432743274314231431054ba43b2b3729172b432713242514051431054bab563b263b372b4324251405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130))).map Grid.toRows)
private def box12112_11_gram140_run0 : Option (Grid 12) := box12112_11_gram140_run0Rows.map Grid.ofRows
private theorem box12112_11_gram140_run0_eq : (box12112_11_gram139_left.bind (run row12112Orientation.signs 32 0x917491646154645374b2b432743274314231431054ba43b2b3729172b432713242514051431054bab563b263b372b4324251405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130)) = box12112_11_gram140_run0 := by decide +kernel

private def box12112_11_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram140_run0.bind (run row12112Orientation.signs 17 0x917491646154645374b2b432743274314231431054ba43b2b3729172b43271324251))).map Grid.toRows)
private def box12112_11_gram140_run32 : Option (Grid 12) := box12112_11_gram140_run32Rows.map Grid.ofRows
private theorem box12112_11_gram140_run32_eq : (box12112_11_gram140_run0.bind (run row12112Orientation.signs 17 0x917491646154645374b2b432743274314231431054ba43b2b3729172b43271324251)) = box12112_11_gram140_run32 := by decide +kernel

private theorem box12112_11_gram140_run : box12112_11_gram139_left.bind (run row12112Orientation.signs 49 0x917491646154645374b2b432743274314231431054ba43b2b3729172b432713242514051431054bab563b263b372b4324251405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130) = box12112_11_gram140_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x917491646154645374b2b432743274314231431054ba43b2b3729172b432713242514051431054bab563b263b372b4324251405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130 box12112_11_gram140_run0_eq (box12112_11_gram140_run32_eq)

def box12112_11_gram140 : Tree 12 := .close 49 0x917491646154645374b2b432743274314231431054ba43b2b3729172b432713242514051431054bab563b263b372b4324251405154bab563b263b372b263b3727285b263b37275324210928672857283b26351635062865275326532613251322130
private theorem box12112_11_gram140_checked : box12112_11_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram140_run (by decide +kernel)

private def box12112_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram139_right.bind (run row12112Orientation.signs 32 0x61434362648143814281846186414231869064804398619781969086429380739362763271327032869176918491439170819271907181969286728590657283918393628652815286327532653281327132613251327032603292712130))).map Grid.toRows)
private def box12112_11_gram141_run0 : Option (Grid 12) := box12112_11_gram141_run0Rows.map Grid.ofRows
private theorem box12112_11_gram141_run0_eq : (box12112_11_gram139_right.bind (run row12112Orientation.signs 32 0x61434362648143814281846186414231869064804398619781969086429380739362763271327032869176918491439170819271907181969286728590657283918393628652815286327532653281327132613251327032603292712130)) = box12112_11_gram141_run0 := by decide +kernel

private def box12112_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram141_run0.bind (run row12112Orientation.signs 15 0x614343626481438142818461864142318690648043986197819690864293))).map Grid.toRows)
private def box12112_11_gram141_run32 : Option (Grid 12) := box12112_11_gram141_run32Rows.map Grid.ofRows
private theorem box12112_11_gram141_run32_eq : (box12112_11_gram141_run0.bind (run row12112Orientation.signs 15 0x614343626481438142818461864142318690648043986197819690864293)) = box12112_11_gram141_run32 := by decide +kernel

private theorem box12112_11_gram141_run : box12112_11_gram139_right.bind (run row12112Orientation.signs 47 0x61434362648143814281846186414231869064804398619781969086429380739362763271327032869176918491439170819271907181969286728590657283918393628652815286327532653281327132613251327032603292712130) = box12112_11_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x61434362648143814281846186414231869064804398619781969086429380739362763271327032869176918491439170819271907181969286728590657283918393628652815286327532653281327132613251327032603292712130 box12112_11_gram141_run0_eq (box12112_11_gram141_run32_eq)

def box12112_11_gram141 : Tree 12 := .close 47 0x61434362648143814281846186414231869064804398619781969086429380739362763271327032869176918491439170819271907181969286728590657283918393628652815286327532653281327132613251327032603292712130
private theorem box12112_11_gram141_checked : box12112_11_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram141_run (by decide +kernel)

def box12112_11_gram139 : Tree 12 := .split 9 0xb37676327285753292867285768350828652 2 3 (26591521590780) box12112_11_gram140 box12112_11_gram141
private theorem box12112_11_gram139_checked : box12112_11_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram139_run box12112_11_gram139_left_eq box12112_11_gram139_right_eq box12112_11_gram140_checked box12112_11_gram141_checked

def box12112_11_gram137 : Tree 12 := .split 3 0x763265326132 2 8 (-171039327981249) box12112_11_gram138 box12112_11_gram139
private theorem box12112_11_gram137_checked : box12112_11_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram137_run box12112_11_gram137_left_eq box12112_11_gram137_right_eq box12112_11_gram138_checked box12112_11_gram139_checked

def box12112_11_gram129 : Tree 12 := .split 6 0x927172857532728386322130 3 6 (-22143845714880) box12112_11_gram130 box12112_11_gram137
private theorem box12112_11_gram129_checked : box12112_11_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram129_run box12112_11_gram129_left_eq box12112_11_gram129_right_eq box12112_11_gram130_checked box12112_11_gram137_checked

private def box12112_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram128_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_11_gram142_run0 : Option (Grid 12) := box12112_11_gram142_run0Rows.map Grid.ofRows
private theorem box12112_11_gram142_run0_eq : (box12112_11_gram128_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130)) = box12112_11_gram142_run0 := by decide +kernel

private theorem box12112_11_gram142_run : box12112_11_gram128_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130) = box12112_11_gram142_run0 :=
  box12112_11_gram142_run0_eq

def box12112_11_gram142 : Tree 12 := .close 11 0x61988196918393628152863281326132513292712130
private theorem box12112_11_gram142_checked : box12112_11_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram142_run (by decide +kernel)

def box12112_11_gram128 : Tree 12 := .split 1 0xa285 2 3 (33659454462044) box12112_11_gram129 box12112_11_gram142
private theorem box12112_11_gram128_checked : box12112_11_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram128_run box12112_11_gram128_left_eq box12112_11_gram128_right_eq box12112_11_gram129_checked box12112_11_gram142_checked

def box12112_11_gram126 : Tree 12 := .split 8 0x86737563726351635162763265326132 2 8 (-182694384847536) box12112_11_gram127 box12112_11_gram128
theorem box12112_11_gram126_checked : box12112_11_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram126_run box12112_11_gram126_left_eq box12112_11_gram126_right_eq box12112_11_gram127_checked box12112_11_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
