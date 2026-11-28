module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_9_gram5_run : box30300_9_gram4_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram4_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram4_left

private def box30300_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_left 0 0 4 5 (91745244138072) false).map Grid.toRows)
private def box30300_9_gram5_left : Option (Grid 12) := box30300_9_gram5_leftRows.map Grid.ofRows
private theorem box30300_9_gram5_left_eq : splitChild? row30300Orientation.signs box30300_9_gram4_left 0 0 4 5 (91745244138072) false = box30300_9_gram5_left := by decide +kernel

private def box30300_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_left 0 0 4 5 (91745244138072) true).map Grid.toRows)
private def box30300_9_gram5_right : Option (Grid 12) := box30300_9_gram5_rightRows.map Grid.ofRows
private theorem box30300_9_gram5_right_eq : splitChild? row30300Orientation.signs box30300_9_gram4_left 0 0 4 5 (91745244138072) true = box30300_9_gram5_right := by decide +kernel

private def box30300_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram5_left.bind (run row30300Orientation.signs 6 0x9651538621948564a2549154))).map Grid.toRows)
private def box30300_9_gram6_run0 : Option (Grid 12) := box30300_9_gram6_run0Rows.map Grid.ofRows
private theorem box30300_9_gram6_run0_eq : (box30300_9_gram5_left.bind (run row30300Orientation.signs 6 0x9651538621948564a2549154)) = box30300_9_gram6_run0 := by decide +kernel

private theorem box30300_9_gram6_run : box30300_9_gram5_left.bind (run row30300Orientation.signs 6 0x9651538621948564a2549154) = box30300_9_gram6_run0 :=
  box30300_9_gram6_run0_eq

private def box30300_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram6_run0 0 0 5 6 (44062660856246) false).map Grid.toRows)
private def box30300_9_gram6_left : Option (Grid 12) := box30300_9_gram6_leftRows.map Grid.ofRows
private theorem box30300_9_gram6_left_eq : splitChild? row30300Orientation.signs box30300_9_gram6_run0 0 0 5 6 (44062660856246) false = box30300_9_gram6_left := by decide +kernel

private def box30300_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram6_run0 0 0 5 6 (44062660856246) true).map Grid.toRows)
private def box30300_9_gram6_right : Option (Grid 12) := box30300_9_gram6_rightRows.map Grid.ofRows
private theorem box30300_9_gram6_right_eq : splitChild? row30300Orientation.signs box30300_9_gram6_run0 0 0 5 6 (44062660856246) true = box30300_9_gram6_right := by decide +kernel

private def box30300_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram6_left.bind (run row30300Orientation.signs 32 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b35062805290515061428650426032405182903210b3a731652194506280526032ba61a361536190513210b19842868265a165816531652165619498648564a6549654b06353625062a652))).map Grid.toRows)
private def box30300_9_gram7_run0 : Option (Grid 12) := box30300_9_gram7_run0Rows.map Grid.ofRows
private theorem box30300_9_gram7_run0_eq : (box30300_9_gram6_left.bind (run row30300Orientation.signs 32 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b35062805290515061428650426032405182903210b3a731652194506280526032ba61a361536190513210b19842868265a165816531652165619498648564a6549654b06353625062a652)) = box30300_9_gram7_run0 := by decide +kernel

private def box30300_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram7_run0.bind (run row30300Orientation.signs 32 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b350628052905150614286))).map Grid.toRows)
private def box30300_9_gram7_run32 : Option (Grid 12) := box30300_9_gram7_run32Rows.map Grid.ofRows
private theorem box30300_9_gram7_run32_eq : (box30300_9_gram7_run0.bind (run row30300Orientation.signs 32 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b350628052905150614286)) = box30300_9_gram7_run32 := by decide +kernel

private def box30300_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram7_run32.bind (run row30300Orientation.signs 21 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6))).map Grid.toRows)
private def box30300_9_gram7_run64 : Option (Grid 12) := box30300_9_gram7_run64Rows.map Grid.ofRows
private theorem box30300_9_gram7_run64_eq : (box30300_9_gram7_run32.bind (run row30300Orientation.signs 21 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6)) = box30300_9_gram7_run64 := by decide +kernel

private theorem box30300_9_gram7_run : box30300_9_gram6_left.bind (run row30300Orientation.signs 85 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b35062805290515061428650426032405182903210b3a731652194506280526032ba61a361536190513210b19842868265a165816531652165619498648564a6549654b06353625062a652) = box30300_9_gram7_run64 :=
  run_from_eq row30300Orientation.signs 32 53 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b35062805290515061428650426032405182903210b3a731652194506280526032ba61a361536190513210b19842868265a165816531652165619498648564a6549654b06353625062a652 box30300_9_gram7_run0_eq (run_from_eq row30300Orientation.signs 32 21 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b350628052905150614286 box30300_9_gram7_run32_eq (box30300_9_gram7_run64_eq))

private def box30300_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram7_run64 0 0 4 5 (80340604592045) false).map Grid.toRows)
private def box30300_9_gram7_left : Option (Grid 12) := box30300_9_gram7_leftRows.map Grid.ofRows
private theorem box30300_9_gram7_left_eq : splitChild? row30300Orientation.signs box30300_9_gram7_run64 0 0 4 5 (80340604592045) false = box30300_9_gram7_left := by decide +kernel

private def box30300_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram7_run64 0 0 4 5 (80340604592045) true).map Grid.toRows)
private def box30300_9_gram7_right : Option (Grid 12) := box30300_9_gram7_rightRows.map Grid.ofRows
private theorem box30300_9_gram7_right_eq : splitChild? row30300Orientation.signs box30300_9_gram7_run64 0 0 4 5 (80340604592045) true = box30300_9_gram7_right := by decide +kernel

private def box30300_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram7_left.bind (run row30300Orientation.signs 23 0x61a771b6b1a6ba73b163716376b176a1b361a36171303120b198a1653165819461949864a65496549154215470b3))).map Grid.toRows)
private def box30300_9_gram8_run0 : Option (Grid 12) := box30300_9_gram8_run0Rows.map Grid.ofRows
private theorem box30300_9_gram8_run0_eq : (box30300_9_gram7_left.bind (run row30300Orientation.signs 23 0x61a771b6b1a6ba73b163716376b176a1b361a36171303120b198a1653165819461949864a65496549154215470b3)) = box30300_9_gram8_run0 := by decide +kernel

private theorem box30300_9_gram8_run : box30300_9_gram7_left.bind (run row30300Orientation.signs 23 0x61a771b6b1a6ba73b163716376b176a1b361a36171303120b198a1653165819461949864a65496549154215470b3) = box30300_9_gram8_run0 :=
  box30300_9_gram8_run0_eq

def box30300_9_gram8 : Tree 12 := .close 23 0x61a771b6b1a6ba73b163716376b176a1b361a36171303120b198a1653165819461949864a65496549154215470b3
private theorem box30300_9_gram8_checked : box30300_9_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram8_run (by decide +kernel)

private def box30300_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram7_right.bind (run row30300Orientation.signs 32 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154ba7350629342504265326032ba61b361a3615361405131203210b19842868265a165316581946194986485649654925491542154506260325361829031203210))).map Grid.toRows)
private def box30300_9_gram9_run0 : Option (Grid 12) := box30300_9_gram9_run0Rows.map Grid.ofRows
private theorem box30300_9_gram9_run0_eq : (box30300_9_gram7_right.bind (run row30300Orientation.signs 32 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154ba7350629342504265326032ba61b361a3615361405131203210b19842868265a165316581946194986485649654925491542154506260325361829031203210)) = box30300_9_gram9_run0 := by decide +kernel

private def box30300_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram9_run0.bind (run row30300Orientation.signs 14 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154))).map Grid.toRows)
private def box30300_9_gram9_run32 : Option (Grid 12) := box30300_9_gram9_run32Rows.map Grid.ofRows
private theorem box30300_9_gram9_run32_eq : (box30300_9_gram9_run0.bind (run row30300Orientation.signs 14 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154)) = box30300_9_gram9_run32 := by decide +kernel

private theorem box30300_9_gram9_run : box30300_9_gram7_right.bind (run row30300Orientation.signs 46 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154ba7350629342504265326032ba61b361a3615361405131203210b19842868265a165316581946194986485649654925491542154506260325361829031203210) = box30300_9_gram9_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154ba7350629342504265326032ba61b361a3615361405131203210b19842868265a165316581946194986485649654925491542154506260325361829031203210 box30300_9_gram9_run0_eq (box30300_9_gram9_run32_eq)

def box30300_9_gram9 : Tree 12 := .close 46 0x65313150312063b993b853a8a3b7b3a7a36561949864856496542154ba7350629342504265326032ba61b361a3615361405131203210b19842868265a165316581946194986485649654925491542154506260325361829031203210
private theorem box30300_9_gram9_checked : box30300_9_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram9_run (by decide +kernel)

def box30300_9_gram7 : Tree 12 := .split 85 0xb098428682652154809385629342829031203210428682652154809385629342905150424051829093b6428650626032905182903210b3a7a3654365316550626032536190513120321093b821545062504260323210428640518290219476b35062805290515061428650426032405182903210b3a731652194506280526032ba61a361536190513210b19842868265a165816531652165619498648564a6549654b06353625062a652 4 5 (80340604592045) box30300_9_gram8 box30300_9_gram9
private theorem box30300_9_gram7_checked : box30300_9_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram7_run box30300_9_gram7_left_eq box30300_9_gram7_right_eq box30300_9_gram8_checked box30300_9_gram9_checked

private def box30300_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram6_right.bind (run row30300Orientation.signs 11 0x5361316553a8a964a654a3615386a685856496546154))).map Grid.toRows)
private def box30300_9_gram10_run0 : Option (Grid 12) := box30300_9_gram10_run0Rows.map Grid.ofRows
private theorem box30300_9_gram10_run0_eq : (box30300_9_gram6_right.bind (run row30300Orientation.signs 11 0x5361316553a8a964a654a3615386a685856496546154)) = box30300_9_gram10_run0 := by decide +kernel

private theorem box30300_9_gram10_run : box30300_9_gram6_right.bind (run row30300Orientation.signs 11 0x5361316553a8a964a654a3615386a685856496546154) = box30300_9_gram10_run0 :=
  box30300_9_gram10_run0_eq

private def box30300_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram10_run0 0 0 4 5 (80340604592045) false).map Grid.toRows)
private def box30300_9_gram10_left : Option (Grid 12) := box30300_9_gram10_leftRows.map Grid.ofRows
private theorem box30300_9_gram10_left_eq : splitChild? row30300Orientation.signs box30300_9_gram10_run0 0 0 4 5 (80340604592045) false = box30300_9_gram10_left := by decide +kernel

private def box30300_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram10_run0 0 0 4 5 (80340604592045) true).map Grid.toRows)
private def box30300_9_gram10_right : Option (Grid 12) := box30300_9_gram10_rightRows.map Grid.ofRows
private theorem box30300_9_gram10_right_eq : splitChild? row30300Orientation.signs box30300_9_gram10_run0 0 0 4 5 (80340604592045) true = box30300_9_gram10_right := by decide +kernel

private def box30300_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram10_left.bind (run row30300Orientation.signs 32 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563b3619361536153a8b198a3b7b3a79385a365316581648154ba61b3615361312053a8b19831a69386a365a16581652165619498648564a954a654965491542154))).map Grid.toRows)
private def box30300_9_gram11_run0 : Option (Grid 12) := box30300_9_gram11_run0Rows.map Grid.ofRows
private theorem box30300_9_gram11_run0_eq : (box30300_9_gram10_left.bind (run row30300Orientation.signs 32 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563b3619361536153a8b198a3b7b3a79385a365316581648154ba61b3615361312053a8b19831a69386a365a16581652165619498648564a954a654965491542154)) = box30300_9_gram11_run0 := by decide +kernel

private def box30300_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram11_run0.bind (run row30300Orientation.signs 16 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563))).map Grid.toRows)
private def box30300_9_gram11_run32 : Option (Grid 12) := box30300_9_gram11_run32Rows.map Grid.ofRows
private theorem box30300_9_gram11_run32_eq : (box30300_9_gram11_run0.bind (run row30300Orientation.signs 16 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563)) = box30300_9_gram11_run32 := by decide +kernel

private theorem box30300_9_gram11_run : box30300_9_gram10_left.bind (run row30300Orientation.signs 48 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563b3619361536153a8b198a3b7b3a79385a365316581648154ba61b3615361312053a8b19831a69386a365a16581652165619498648564a954a654965491542154) = box30300_9_gram11_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563b3619361536153a8b198a3b7b3a79385a365316581648154ba61b3615361312053a8b19831a69386a365a16581652165619498648564a954a654965491542154 box30300_9_gram11_run0_eq (box30300_9_gram11_run32_eq)

def box30300_9_gram11 : Tree 12 := .close 48 0xa6535361a631312063b993b8a3b7b3a7ba95a16531652165619496b3ba73b563b3619361536153a8b198a3b7b3a79385a365316581648154ba61b3615361312053a8b19831a69386a365a16581652165619498648564a954a654965491542154
private theorem box30300_9_gram11_checked : box30300_9_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram11_run (by decide +kernel)

private def box30300_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram10_right.bind (run row30300Orientation.signs 32 0x51b9b59891b6b896b1966194986496b3b563b16353a8a3b7b3a793b6ba73ba61b361b163a3619361b198b3a731658154ba61a3615361312053a8b1989386a195a68521658194619498648564a9549654915481542154))).map Grid.toRows)
private def box30300_9_gram12_run0 : Option (Grid 12) := box30300_9_gram12_run0Rows.map Grid.ofRows
private theorem box30300_9_gram12_run0_eq : (box30300_9_gram10_right.bind (run row30300Orientation.signs 32 0x51b9b59891b6b896b1966194986496b3b563b16353a8a3b7b3a793b6ba73ba61b361b163a3619361b198b3a731658154ba61a3615361312053a8b1989386a195a68521658194619498648564a9549654915481542154)) = box30300_9_gram12_run0 := by decide +kernel

private def box30300_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram12_run0.bind (run row30300Orientation.signs 11 0x51b9b59891b6b896b1966194986496b3b563b16353a8))).map Grid.toRows)
private def box30300_9_gram12_run32 : Option (Grid 12) := box30300_9_gram12_run32Rows.map Grid.ofRows
private theorem box30300_9_gram12_run32_eq : (box30300_9_gram12_run0.bind (run row30300Orientation.signs 11 0x51b9b59891b6b896b1966194986496b3b563b16353a8)) = box30300_9_gram12_run32 := by decide +kernel

private theorem box30300_9_gram12_run : box30300_9_gram10_right.bind (run row30300Orientation.signs 43 0x51b9b59891b6b896b1966194986496b3b563b16353a8a3b7b3a793b6ba73ba61b361b163a3619361b198b3a731658154ba61a3615361312053a8b1989386a195a68521658194619498648564a9549654915481542154) = box30300_9_gram12_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x51b9b59891b6b896b1966194986496b3b563b16353a8a3b7b3a793b6ba73ba61b361b163a3619361b198b3a731658154ba61a3615361312053a8b1989386a195a68521658194619498648564a9549654915481542154 box30300_9_gram12_run0_eq (box30300_9_gram12_run32_eq)

def box30300_9_gram12 : Tree 12 := .close 43 0x51b9b59891b6b896b1966194986496b3b563b16353a8a3b7b3a793b6ba73ba61b361b163a3619361b198b3a731658154ba61a3615361312053a8b1989386a195a68521658194619498648564a9549654915481542154
private theorem box30300_9_gram12_checked : box30300_9_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram12_run (by decide +kernel)

def box30300_9_gram10 : Tree 12 := .split 11 0x5361316553a8a964a654a3615386a685856496546154 4 5 (80340604592045) box30300_9_gram11 box30300_9_gram12
private theorem box30300_9_gram10_checked : box30300_9_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram10_run box30300_9_gram10_left_eq box30300_9_gram10_right_eq box30300_9_gram11_checked box30300_9_gram12_checked

def box30300_9_gram6 : Tree 12 := .split 6 0x9651538621948564a2549154 5 6 (44062660856246) box30300_9_gram7 box30300_9_gram10
private theorem box30300_9_gram6_checked : box30300_9_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram6_run box30300_9_gram6_left_eq box30300_9_gram6_right_eq box30300_9_gram7_checked box30300_9_gram10_checked

private def box30300_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram5_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_9_gram13_run0 : Option (Grid 12) := box30300_9_gram13_run0Rows.map Grid.ofRows
private theorem box30300_9_gram13_run0_eq : (box30300_9_gram5_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_9_gram13_run0 := by decide +kernel

private theorem box30300_9_gram13_run : box30300_9_gram5_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_9_gram13_run0 :=
  box30300_9_gram13_run0_eq

private def box30300_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram13_run0 0 0 5 6 (44062660856246) false).map Grid.toRows)
private def box30300_9_gram13_left : Option (Grid 12) := box30300_9_gram13_leftRows.map Grid.ofRows
private theorem box30300_9_gram13_left_eq : splitChild? row30300Orientation.signs box30300_9_gram13_run0 0 0 5 6 (44062660856246) false = box30300_9_gram13_left := by decide +kernel

private def box30300_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram13_run0 0 0 5 6 (44062660856246) true).map Grid.toRows)
private def box30300_9_gram13_right : Option (Grid 12) := box30300_9_gram13_rightRows.map Grid.ofRows
private theorem box30300_9_gram13_right_eq : splitChild? row30300Orientation.signs box30300_9_gram13_run0 0 0 5 6 (44062660856246) true = box30300_9_gram13_right := by decide +kernel

private def box30300_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram13_left.bind (run row30300Orientation.signs 32 0xb198428621548290312042862154809250619051506260325061405182903210428650626032506190518290312032102154506260323210428650619051829080925062603250619051215032103165219450626032536150616051321042863165603253618290321031659051538682658165216580656194986485649654536250629651))).map Grid.toRows)
private def box30300_9_gram14_run0 : Option (Grid 12) := box30300_9_gram14_run0Rows.map Grid.ofRows
private theorem box30300_9_gram14_run0_eq : (box30300_9_gram13_left.bind (run row30300Orientation.signs 32 0xb198428621548290312042862154809250619051506260325061405182903210428650626032506190518290312032102154506260323210428650619051829080925062603250619051215032103165219450626032536150616051321042863165603253618290321031659051538682658165216580656194986485649654536250629651)) = box30300_9_gram14_run0 := by decide +kernel

private def box30300_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram14_run0.bind (run row30300Orientation.signs 32 0xb1984286215482903120428621548092506190515062603250614051829032104286506260325061905182903120321021545062603232104286506190518290809250626032))).map Grid.toRows)
private def box30300_9_gram14_run32 : Option (Grid 12) := box30300_9_gram14_run32Rows.map Grid.ofRows
private theorem box30300_9_gram14_run32_eq : (box30300_9_gram14_run0.bind (run row30300Orientation.signs 32 0xb1984286215482903120428621548092506190515062603250614051829032104286506260325061905182903120321021545062603232104286506190518290809250626032)) = box30300_9_gram14_run32 := by decide +kernel

private def box30300_9_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram14_run32.bind (run row30300Orientation.signs 3 0xb19842862154))).map Grid.toRows)
private def box30300_9_gram14_run64 : Option (Grid 12) := box30300_9_gram14_run64Rows.map Grid.ofRows
private theorem box30300_9_gram14_run64_eq : (box30300_9_gram14_run32.bind (run row30300Orientation.signs 3 0xb19842862154)) = box30300_9_gram14_run64 := by decide +kernel

private theorem box30300_9_gram14_run : box30300_9_gram13_left.bind (run row30300Orientation.signs 67 0xb198428621548290312042862154809250619051506260325061405182903210428650626032506190518290312032102154506260323210428650619051829080925062603250619051215032103165219450626032536150616051321042863165603253618290321031659051538682658165216580656194986485649654536250629651) = box30300_9_gram14_run64 :=
  run_from_eq row30300Orientation.signs 32 35 0xb198428621548290312042862154809250619051506260325061405182903210428650626032506190518290312032102154506260323210428650619051829080925062603250619051215032103165219450626032536150616051321042863165603253618290321031659051538682658165216580656194986485649654536250629651 box30300_9_gram14_run0_eq (run_from_eq row30300Orientation.signs 32 3 0xb1984286215482903120428621548092506190515062603250614051829032104286506260325061905182903120321021545062603232104286506190518290809250626032 box30300_9_gram14_run32_eq (box30300_9_gram14_run64_eq))

private def box30300_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram14_run64 0 0 4 5 (103149883684098) false).map Grid.toRows)
private def box30300_9_gram14_left : Option (Grid 12) := box30300_9_gram14_leftRows.map Grid.ofRows
private theorem box30300_9_gram14_left_eq : splitChild? row30300Orientation.signs box30300_9_gram14_run64 0 0 4 5 (103149883684098) false = box30300_9_gram14_left := by decide +kernel

private def box30300_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram14_run64 0 0 4 5 (103149883684098) true).map Grid.toRows)
private def box30300_9_gram14_right : Option (Grid 12) := box30300_9_gram14_rightRows.map Grid.ofRows
private theorem box30300_9_gram14_right_eq : splitChild? row30300Orientation.signs box30300_9_gram14_run64 0 0 4 5 (103149883684098) true = box30300_9_gram14_right := by decide +kernel

private def box30300_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram14_left.bind (run row30300Orientation.signs 32 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba61536150616051405182908140213031203210b1984286a6858265316580658194619498648564965491542154905450626032b5619051605140518140532031203210))).map Grid.toRows)
private def box30300_9_gram15_run0 : Option (Grid 12) := box30300_9_gram15_run0Rows.map Grid.ofRows
private theorem box30300_9_gram15_run0_eq : (box30300_9_gram14_left.bind (run row30300Orientation.signs 32 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba61536150616051405182908140213031203210b1984286a6858265316580658194619498648564965491542154905450626032b5619051605140518140532031203210)) = box30300_9_gram15_run0 := by decide +kernel

private def box30300_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram15_run0.bind (run row30300Orientation.signs 32 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba615361))).map Grid.toRows)
private def box30300_9_gram15_run32 : Option (Grid 12) := box30300_9_gram15_run32Rows.map Grid.ofRows
private theorem box30300_9_gram15_run32_eq : (box30300_9_gram15_run0.bind (run row30300Orientation.signs 32 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba615361)) = box30300_9_gram15_run32 := by decide +kernel

private def box30300_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram15_run32.bind (run row30300Orientation.signs 19 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b1635062))).map Grid.toRows)
private def box30300_9_gram15_run64 : Option (Grid 12) := box30300_9_gram15_run64Rows.map Grid.ofRows
private theorem box30300_9_gram15_run64_eq : (box30300_9_gram15_run32.bind (run row30300Orientation.signs 19 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b1635062)) = box30300_9_gram15_run64 := by decide +kernel

private theorem box30300_9_gram15_run : box30300_9_gram14_left.bind (run row30300Orientation.signs 83 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba61536150616051405182908140213031203210b1984286a6858265316580658194619498648564965491542154905450626032b5619051605140518140532031203210) = box30300_9_gram15_run64 :=
  run_from_eq row30300Orientation.signs 32 51 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba61536150616051405182908140213031203210b1984286a6858265316580658194619498648564965491542154905450626032b5619051605140518140532031203210 box30300_9_gram15_run0_eq (run_from_eq row30300Orientation.signs 32 19 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba615361 box30300_9_gram15_run32_eq (box30300_9_gram15_run64_eq))

def box30300_9_gram15 : Tree 12 := .close 83 0xb36163513150312053a8b198a3b7b3a7b365a365819461949864856496542154ba73b163506265326032ba61b361a361506181406320532031203210b598b198b3a74286a685a365a165316540658194619498648564965421548062506265326032ba61536150616051405182908140213031203210b1984286a6858265316580658194619498648564965491542154905450626032b5619051605140518140532031203210
private theorem box30300_9_gram15_checked : box30300_9_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram15_run (by decide +kernel)

private def box30300_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram14_right.bind (run row30300Orientation.signs 32 0x53a8a3b7b365a36585646532ba61b16063205320b198b098a1658065905450626032b06150619051605181403210b598a685b59481946194986485649654915421544051))).map Grid.toRows)
private def box30300_9_gram16_run0 : Option (Grid 12) := box30300_9_gram16_run0Rows.map Grid.ofRows
private theorem box30300_9_gram16_run0_eq : (box30300_9_gram14_right.bind (run row30300Orientation.signs 32 0x53a8a3b7b365a36585646532ba61b16063205320b198b098a1658065905450626032b06150619051605181403210b598a685b59481946194986485649654915421544051)) = box30300_9_gram16_run0 := by decide +kernel

private def box30300_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram16_run0.bind (run row30300Orientation.signs 2 0x53a8a3b7))).map Grid.toRows)
private def box30300_9_gram16_run32 : Option (Grid 12) := box30300_9_gram16_run32Rows.map Grid.ofRows
private theorem box30300_9_gram16_run32_eq : (box30300_9_gram16_run0.bind (run row30300Orientation.signs 2 0x53a8a3b7)) = box30300_9_gram16_run32 := by decide +kernel

private theorem box30300_9_gram16_run : box30300_9_gram14_right.bind (run row30300Orientation.signs 34 0x53a8a3b7b365a36585646532ba61b16063205320b198b098a1658065905450626032b06150619051605181403210b598a685b59481946194986485649654915421544051) = box30300_9_gram16_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x53a8a3b7b365a36585646532ba61b16063205320b198b098a1658065905450626032b06150619051605181403210b598a685b59481946194986485649654915421544051 box30300_9_gram16_run0_eq (box30300_9_gram16_run32_eq)

def box30300_9_gram16 : Tree 12 := .close 34 0x53a8a3b7b365a36585646532ba61b16063205320b198b098a1658065905450626032b06150619051605181403210b598a685b59481946194986485649654915421544051
private theorem box30300_9_gram16_checked : box30300_9_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram16_run (by decide +kernel)

def box30300_9_gram14 : Tree 12 := .split 67 0xb198428621548290312042862154809250619051506260325061405182903210428650626032506190518290312032102154506260323210428650619051829080925062603250619051215032103165219450626032536150616051321042863165603253618290321031659051538682658165216580656194986485649654536250629651 4 5 (103149883684098) box30300_9_gram15 box30300_9_gram16
private theorem box30300_9_gram14_checked : box30300_9_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram14_run box30300_9_gram14_left_eq box30300_9_gram14_right_eq box30300_9_gram15_checked box30300_9_gram16_checked

private def box30300_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465))).map Grid.toRows)
private def box30300_9_gram17_run0 : Option (Grid 12) := box30300_9_gram17_run0Rows.map Grid.ofRows
private theorem box30300_9_gram17_run0_eq : (box30300_9_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465)) = box30300_9_gram17_run0 := by decide +kernel

private theorem box30300_9_gram17_run : box30300_9_gram13_right.bind (run row30300Orientation.signs 3 0xb5949651b465) = box30300_9_gram17_run0 :=
  box30300_9_gram17_run0_eq

private def box30300_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram17_run0 0 0 4 5 (103149883684098) false).map Grid.toRows)
private def box30300_9_gram17_left : Option (Grid 12) := box30300_9_gram17_leftRows.map Grid.ofRows
private theorem box30300_9_gram17_left_eq : splitChild? row30300Orientation.signs box30300_9_gram17_run0 0 0 4 5 (103149883684098) false = box30300_9_gram17_left := by decide +kernel

private def box30300_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram17_run0 0 0 4 5 (103149883684098) true).map Grid.toRows)
private def box30300_9_gram17_right : Option (Grid 12) := box30300_9_gram17_rightRows.map Grid.ofRows
private theorem box30300_9_gram17_right_eq : splitChild? row30300Orientation.signs box30300_9_gram17_run0 0 0 4 5 (103149883684098) true = box30300_9_gram17_right := by decide +kernel

private def box30300_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram17_left.bind (run row30300Orientation.signs 16 0xb3a73165a36153a8a195a954a361a964a685b194619421945384856496549154))).map Grid.toRows)
private def box30300_9_gram18_run0 : Option (Grid 12) := box30300_9_gram18_run0Rows.map Grid.ofRows
private theorem box30300_9_gram18_run0_eq : (box30300_9_gram17_left.bind (run row30300Orientation.signs 16 0xb3a73165a36153a8a195a954a361a964a685b194619421945384856496549154)) = box30300_9_gram18_run0 := by decide +kernel

private theorem box30300_9_gram18_run : box30300_9_gram17_left.bind (run row30300Orientation.signs 16 0xb3a73165a36153a8a195a954a361a964a685b194619421945384856496549154) = box30300_9_gram18_run0 :=
  box30300_9_gram18_run0_eq

private def box30300_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram18_run0 0 0 5 6 (54435287853412) false).map Grid.toRows)
private def box30300_9_gram18_left : Option (Grid 12) := box30300_9_gram18_leftRows.map Grid.ofRows
private theorem box30300_9_gram18_left_eq : splitChild? row30300Orientation.signs box30300_9_gram18_run0 0 0 5 6 (54435287853412) false = box30300_9_gram18_left := by decide +kernel

private def box30300_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram18_run0 0 0 5 6 (54435287853412) true).map Grid.toRows)
private def box30300_9_gram18_right : Option (Grid 12) := box30300_9_gram18_rightRows.map Grid.ofRows
private theorem box30300_9_gram18_right_eq : splitChild? row30300Orientation.signs box30300_9_gram18_run0 0 0 5 6 (54435287853412) true = box30300_9_gram18_right := by decide +kernel

private def box30300_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram18_left.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b196a195a985a6858165316521656194a9649864856496545361))).map Grid.toRows)
private def box30300_9_gram19_run0 : Option (Grid 12) := box30300_9_gram19_run0Rows.map Grid.ofRows
private theorem box30300_9_gram19_run0_eq : (box30300_9_gram18_left.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b196a195a985a6858165316521656194a9649864856496545361)) = box30300_9_gram19_run0 := by decide +kernel

private theorem box30300_9_gram19_run : box30300_9_gram18_left.bind (run row30300Orientation.signs 24 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b196a195a985a6858165316521656194a9649864856496545361) = box30300_9_gram19_run0 :=
  box30300_9_gram19_run0_eq

def box30300_9_gram19 : Tree 12 := .close 24 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b196a195a985a6858165316521656194a9649864856496545361
private theorem box30300_9_gram19_checked : box30300_9_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram19_run (by decide +kernel)

private def box30300_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram18_right.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b196a195a985a685b16521656194986485649654))).map Grid.toRows)
private def box30300_9_gram20_run0 : Option (Grid 12) := box30300_9_gram20_run0Rows.map Grid.ofRows
private theorem box30300_9_gram20_run0_eq : (box30300_9_gram18_right.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b196a195a985a685b16521656194986485649654)) = box30300_9_gram20_run0 := by decide +kernel

private theorem box30300_9_gram20_run : box30300_9_gram18_right.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b196a195a985a685b16521656194986485649654) = box30300_9_gram20_run0 :=
  box30300_9_gram20_run0_eq

def box30300_9_gram20 : Tree 12 := .close 15 0xa3b7ba61b361a3613120b196a195a985a685b16521656194986485649654
private theorem box30300_9_gram20_checked : box30300_9_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram20_run (by decide +kernel)

def box30300_9_gram18 : Tree 12 := .split 16 0xb3a73165a36153a8a195a954a361a964a685b194619421945384856496549154 5 6 (54435287853412) box30300_9_gram19 box30300_9_gram20
private theorem box30300_9_gram18_checked : box30300_9_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram18_run box30300_9_gram18_left_eq box30300_9_gram18_right_eq box30300_9_gram19_checked box30300_9_gram20_checked

private def box30300_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram17_right.bind (run row30300Orientation.signs 23 0x316553a853203120216521542150506150426032a36140513260605250619386a685b194619485649654a2549154))).map Grid.toRows)
private def box30300_9_gram21_run0 : Option (Grid 12) := box30300_9_gram21_run0Rows.map Grid.ofRows
private theorem box30300_9_gram21_run0_eq : (box30300_9_gram17_right.bind (run row30300Orientation.signs 23 0x316553a853203120216521542150506150426032a36140513260605250619386a685b194619485649654a2549154)) = box30300_9_gram21_run0 := by decide +kernel

private theorem box30300_9_gram21_run : box30300_9_gram17_right.bind (run row30300Orientation.signs 23 0x316553a853203120216521542150506150426032a36140513260605250619386a685b194619485649654a2549154) = box30300_9_gram21_run0 :=
  box30300_9_gram21_run0_eq

private def box30300_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram21_run0 0 0 5 6 (54435287853412) false).map Grid.toRows)
private def box30300_9_gram21_left : Option (Grid 12) := box30300_9_gram21_leftRows.map Grid.ofRows
private theorem box30300_9_gram21_left_eq : splitChild? row30300Orientation.signs box30300_9_gram21_run0 0 0 5 6 (54435287853412) false = box30300_9_gram21_left := by decide +kernel

private def box30300_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram21_run0 0 0 5 6 (54435287853412) true).map Grid.toRows)
private def box30300_9_gram21_right : Option (Grid 12) := box30300_9_gram21_rightRows.map Grid.ofRows
private theorem box30300_9_gram21_right_eq : splitChild? row30300Orientation.signs box30300_9_gram21_run0 0 0 5 6 (54435287853412) true = box30300_9_gram21_right := by decide +kernel

private def box30300_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram21_left.bind (run row30300Orientation.signs 27 0x635263a1321053a8a3b7a195a985ba65b365a3653165a964a9545361312053a8b598a6856385a3652165619498648564965453625361))).map Grid.toRows)
private def box30300_9_gram22_run0 : Option (Grid 12) := box30300_9_gram22_run0Rows.map Grid.ofRows
private theorem box30300_9_gram22_run0_eq : (box30300_9_gram21_left.bind (run row30300Orientation.signs 27 0x635263a1321053a8a3b7a195a985ba65b365a3653165a964a9545361312053a8b598a6856385a3652165619498648564965453625361)) = box30300_9_gram22_run0 := by decide +kernel

private theorem box30300_9_gram22_run : box30300_9_gram21_left.bind (run row30300Orientation.signs 27 0x635263a1321053a8a3b7a195a985ba65b365a3653165a964a9545361312053a8b598a6856385a3652165619498648564965453625361) = box30300_9_gram22_run0 :=
  box30300_9_gram22_run0_eq

def box30300_9_gram22 : Tree 12 := .close 27 0x635263a1321053a8a3b7a195a985ba65b365a3653165a964a9545361312053a8b598a6856385a3652165619498648564965453625361
private theorem box30300_9_gram22_checked : box30300_9_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram22_run (by decide +kernel)

private def box30300_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram21_right.bind (run row30300Orientation.signs 32 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a797b5a1956385b865b365a365316572a4b194a9649254ba615361312053a8b59874b6b496b19676a5a685b4657465a36542658165216598648564a65496545361))).map Grid.toRows)
private def box30300_9_gram23_run0 : Option (Grid 12) := box30300_9_gram23_run0Rows.map Grid.ofRows
private theorem box30300_9_gram23_run0_eq : (box30300_9_gram21_right.bind (run row30300Orientation.signs 32 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a797b5a1956385b865b365a365316572a4b194a9649254ba615361312053a8b59874b6b496b19676a5a685b4657465a36542658165216598648564a65496545361)) = box30300_9_gram23_run0 := by decide +kernel

private def box30300_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram23_run0.bind (run row30300Orientation.signs 26 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a7))).map Grid.toRows)
private def box30300_9_gram23_run32 : Option (Grid 12) := box30300_9_gram23_run32Rows.map Grid.ofRows
private theorem box30300_9_gram23_run32_eq : (box30300_9_gram23_run0.bind (run row30300Orientation.signs 26 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a7)) = box30300_9_gram23_run32 := by decide +kernel

private theorem box30300_9_gram23_run : box30300_9_gram21_right.bind (run row30300Orientation.signs 58 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a797b5a1956385b865b365a365316572a4b194a9649254ba615361312053a8b59874b6b496b19676a5a685b4657465a36542658165216598648564a65496545361) = box30300_9_gram23_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a797b5a1956385b865b365a365316572a4b194a9649254ba615361312053a8b59874b6b496b19676a5a685b4657465a36542658165216598648564a65496545361 box30300_9_gram23_run0_eq (box30300_9_gram23_run32_eq)

def box30300_9_gram23 : Tree 12 := .close 58 0xa3b7a395ba85a985b865b365859393615361a9415398319893b7b3a7a1956385b3659732ba6193615361a9413210b59893b7b3a797b5a1956385b865b365a365316572a4b194a9649254ba615361312053a8b59874b6b496b19676a5a685b4657465a36542658165216598648564a65496545361
private theorem box30300_9_gram23_checked : box30300_9_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram23_run (by decide +kernel)

def box30300_9_gram21 : Tree 12 := .split 23 0x316553a853203120216521542150506150426032a36140513260605250619386a685b194619485649654a2549154 5 6 (54435287853412) box30300_9_gram22 box30300_9_gram23
private theorem box30300_9_gram21_checked : box30300_9_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram21_run box30300_9_gram21_left_eq box30300_9_gram21_right_eq box30300_9_gram22_checked box30300_9_gram23_checked

def box30300_9_gram17 : Tree 12 := .split 3 0xb5949651b465 4 5 (103149883684098) box30300_9_gram18 box30300_9_gram21
private theorem box30300_9_gram17_checked : box30300_9_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram17_run box30300_9_gram17_left_eq box30300_9_gram17_right_eq box30300_9_gram18_checked box30300_9_gram21_checked

def box30300_9_gram13 : Tree 12 := .split 2 0x21949154 5 6 (44062660856246) box30300_9_gram14 box30300_9_gram17
private theorem box30300_9_gram13_checked : box30300_9_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram13_run box30300_9_gram13_left_eq box30300_9_gram13_right_eq box30300_9_gram14_checked box30300_9_gram17_checked

def box30300_9_gram5 : Tree 12 := .split 0 0x0 4 5 (91745244138072) box30300_9_gram6 box30300_9_gram13
theorem box30300_9_gram5_checked : box30300_9_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram5_run box30300_9_gram5_left_eq box30300_9_gram5_right_eq box30300_9_gram6_checked box30300_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
