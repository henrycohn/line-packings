module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram24_left.bind (run row27768Orientation.signs 2 0xa0324051))).map Grid.toRows)
private def box27768_14_gram25_run0 : Option (Grid 12) := box27768_14_gram25_run0Rows.map Grid.ofRows
private theorem box27768_14_gram25_run0_eq : (box27768_14_gram24_left.bind (run row27768Orientation.signs 2 0xa0324051)) = box27768_14_gram25_run0 := by decide +kernel

private theorem box27768_14_gram25_run : box27768_14_gram24_left.bind (run row27768Orientation.signs 2 0xa0324051) = box27768_14_gram25_run0 :=
  box27768_14_gram25_run0_eq

private def box27768_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram25_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27768_14_gram25_left : Option (Grid 12) := box27768_14_gram25_leftRows.map Grid.ofRows
private theorem box27768_14_gram25_left_eq : splitChild? row27768Orientation.signs box27768_14_gram25_run0 0 0 1 2 (76520715190640) false = box27768_14_gram25_left := by decide +kernel

private def box27768_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram25_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27768_14_gram25_right : Option (Grid 12) := box27768_14_gram25_rightRows.map Grid.ofRows
private theorem box27768_14_gram25_right_eq : splitChild? row27768Orientation.signs box27768_14_gram25_run0 0 0 1 2 (76520715190640) true = box27768_14_gram25_right := by decide +kernel

private def box27768_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram25_left.bind (run row27768Orientation.signs 27 0xa3217154905363727532a2717321a0219540715492537532a27173217354a054a4527642753273514351a25142517521532152103210))).map Grid.toRows)
private def box27768_14_gram26_run0 : Option (Grid 12) := box27768_14_gram26_run0Rows.map Grid.ofRows
private theorem box27768_14_gram26_run0_eq : (box27768_14_gram25_left.bind (run row27768Orientation.signs 27 0xa3217154905363727532a2717321a0219540715492537532a27173217354a054a4527642753273514351a25142517521532152103210)) = box27768_14_gram26_run0 := by decide +kernel

private theorem box27768_14_gram26_run : box27768_14_gram25_left.bind (run row27768Orientation.signs 27 0xa3217154905363727532a2717321a0219540715492537532a27173217354a054a4527642753273514351a25142517521532152103210) = box27768_14_gram26_run0 :=
  box27768_14_gram26_run0_eq

private def box27768_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram26_run0 0 0 0 5 (87908738490621) false).map Grid.toRows)
private def box27768_14_gram26_left : Option (Grid 12) := box27768_14_gram26_leftRows.map Grid.ofRows
private theorem box27768_14_gram26_left_eq : splitChild? row27768Orientation.signs box27768_14_gram26_run0 0 0 0 5 (87908738490621) false = box27768_14_gram26_left := by decide +kernel

private def box27768_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram26_run0 0 0 0 5 (87908738490621) true).map Grid.toRows)
private def box27768_14_gram26_right : Option (Grid 12) := box27768_14_gram26_rightRows.map Grid.ofRows
private theorem box27768_14_gram26_right_eq : splitChild? row27768Orientation.signs box27768_14_gram26_run0 0 0 0 5 (87908738490621) true = box27768_14_gram26_right := by decide +kernel

private def box27768_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram26_left.bind (run row27768Orientation.signs 32 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a152974298327632753287a182a1a27173214350915095408230b26497547154705480a392539053b49264726372a3526352615260527532405142317321532143509250325095405210))).map Grid.toRows)
private def box27768_14_gram27_run0 : Option (Grid 12) := box27768_14_gram27_run0Rows.map Grid.ofRows
private theorem box27768_14_gram27_run0_eq : (box27768_14_gram26_left.bind (run row27768Orientation.signs 32 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a152974298327632753287a182a1a27173214350915095408230b26497547154705480a392539053b49264726372a3526352615260527532405142317321532143509250325095405210)) = box27768_14_gram27_run0 := by decide +kernel

private def box27768_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram27_run0.bind (run row27768Orientation.signs 32 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a1529742983276327532))).map Grid.toRows)
private def box27768_14_gram27_run32 : Option (Grid 12) := box27768_14_gram27_run32Rows.map Grid.ofRows
private theorem box27768_14_gram27_run32_eq : (box27768_14_gram27_run0.bind (run row27768Orientation.signs 32 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a1529742983276327532)) = box27768_14_gram27_run32 := by decide +kernel

private def box27768_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram27_run32.bind (run row27768Orientation.signs 25 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a2717321))).map Grid.toRows)
private def box27768_14_gram27_run64 : Option (Grid 12) := box27768_14_gram27_run64Rows.map Grid.ofRows
private theorem box27768_14_gram27_run64_eq : (box27768_14_gram27_run32.bind (run row27768Orientation.signs 25 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a2717321)) = box27768_14_gram27_run64 := by decide +kernel

private theorem box27768_14_gram27_run : box27768_14_gram26_left.bind (run row27768Orientation.signs 89 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a152974298327632753287a182a1a27173214350915095408230b26497547154705480a392539053b49264726372a3526352615260527532405142317321532143509250325095405210) = box27768_14_gram27_run64 :=
  run_from_eq row27768Orientation.signs 32 57 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a152974298327632753287a182a1a27173214350915095408230b26497547154705480a392539053b49264726372a3526352615260527532405142317321532143509250325095405210 box27768_14_gram27_run0_eq (run_from_eq row27768Orientation.signs 32 25 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a1529742983276327532 box27768_14_gram27_run32_eq (box27768_14_gram27_run64_eq))

def box27768_14_gram27 : Tree 12 := .close 89 0xb463b362b281b49063b9b3a882b6ba65b365b165b065b084b593b193a67263726072b362b062a35276328432b281a27173218021b490964095406120b3a882b6b17682a5b165735471547054b59385938493b1938193b78386739053b79263726072b362b062a352a152974298327632753287a182a1a27173214350915095408230b26497547154705480a392539053b49264726372a3526352615260527532405142317321532143509250325095405210
private theorem box27768_14_gram27_checked : box27768_14_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram27_run (by decide +kernel)

private def box27768_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram26_right.bind (run row27768Orientation.signs 11 0x915480a391509540b264a05490534051423143509540))).map Grid.toRows)
private def box27768_14_gram28_run0 : Option (Grid 12) := box27768_14_gram28_run0Rows.map Grid.ofRows
private theorem box27768_14_gram28_run0_eq : (box27768_14_gram26_right.bind (run row27768Orientation.signs 11 0x915480a391509540b264a05490534051423143509540)) = box27768_14_gram28_run0 := by decide +kernel

private theorem box27768_14_gram28_run : box27768_14_gram26_right.bind (run row27768Orientation.signs 11 0x915480a391509540b264a05490534051423143509540) = box27768_14_gram28_run0 :=
  box27768_14_gram28_run0_eq

private def box27768_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram28_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27768_14_gram28_left : Option (Grid 12) := box27768_14_gram28_leftRows.map Grid.ofRows
private theorem box27768_14_gram28_left_eq : splitChild? row27768Orientation.signs box27768_14_gram28_run0 0 0 1 2 (68563656368651) false = box27768_14_gram28_left := by decide +kernel

private def box27768_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram28_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27768_14_gram28_right : Option (Grid 12) := box27768_14_gram28_rightRows.map Grid.ofRows
private theorem box27768_14_gram28_right_eq : splitChild? row27768Orientation.signs box27768_14_gram28_run0 0 0 1 2 (68563656368651) true = box27768_14_gram28_right := by decide +kernel

private def box27768_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram28_left.bind (run row27768Orientation.signs 32 0xb593b5636372b3627632b281827163b9b3a882a5b365b5938593b193ba926372b362a952a352a2717321964071548193a983965392536372a352635260429832753282a1a2714251a321732153219250823052103210))).map Grid.toRows)
private def box27768_14_gram29_run0 : Option (Grid 12) := box27768_14_gram29_run0Rows.map Grid.ofRows
private theorem box27768_14_gram29_run0_eq : (box27768_14_gram28_left.bind (run row27768Orientation.signs 32 0xb593b5636372b3627632b281827163b9b3a882a5b365b5938593b193ba926372b362a952a352a2717321964071548193a983965392536372a352635260429832753282a1a2714251a321732153219250823052103210)) = box27768_14_gram29_run0 := by decide +kernel

private def box27768_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram29_run0.bind (run row27768Orientation.signs 11 0xb593b5636372b3627632b281827163b9b3a882a5b365))).map Grid.toRows)
private def box27768_14_gram29_run32 : Option (Grid 12) := box27768_14_gram29_run32Rows.map Grid.ofRows
private theorem box27768_14_gram29_run32_eq : (box27768_14_gram29_run0.bind (run row27768Orientation.signs 11 0xb593b5636372b3627632b281827163b9b3a882a5b365)) = box27768_14_gram29_run32 := by decide +kernel

private theorem box27768_14_gram29_run : box27768_14_gram28_left.bind (run row27768Orientation.signs 43 0xb593b5636372b3627632b281827163b9b3a882a5b365b5938593b193ba926372b362a952a352a2717321964071548193a983965392536372a352635260429832753282a1a2714251a321732153219250823052103210) = box27768_14_gram29_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0xb593b5636372b3627632b281827163b9b3a882a5b365b5938593b193ba926372b362a952a352a2717321964071548193a983965392536372a352635260429832753282a1a2714251a321732153219250823052103210 box27768_14_gram29_run0_eq (box27768_14_gram29_run32_eq)

def box27768_14_gram29 : Tree 12 := .close 43 0xb593b5636372b3627632b281827163b9b3a882a5b365b5938593b193ba926372b362a952a352a2717321964071548193a983965392536372a352635260429832753282a1a2714251a321732153219250823052103210
private theorem box27768_14_gram29_checked : box27768_14_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram29_run (by decide +kernel)

private def box27768_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram28_right.bind (run row27768Orientation.signs 32 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b04360729832763275328432803287a182a1a27173217021b4909540b365b065b06471547054b59381939053b4926472b3626352615260529832753282a1a2714251732153219250823052103210))).map Grid.toRows)
private def box27768_14_gram30_run0 : Option (Grid 12) := box27768_14_gram30_run0Rows.map Grid.ofRows
private theorem box27768_14_gram30_run0_eq : (box27768_14_gram28_right.bind (run row27768Orientation.signs 32 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b04360729832763275328432803287a182a1a27173217021b4909540b365b065b06471547054b59381939053b4926472b3626352615260529832753282a1a2714251732153219250823052103210)) = box27768_14_gram30_run0 := by decide +kernel

private def box27768_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram30_run0.bind (run row27768Orientation.signs 27 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b043607298327632753284328032))).map Grid.toRows)
private def box27768_14_gram30_run32 : Option (Grid 12) := box27768_14_gram30_run32Rows.map Grid.ofRows
private theorem box27768_14_gram30_run32_eq : (box27768_14_gram30_run0.bind (run row27768Orientation.signs 27 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b043607298327632753284328032)) = box27768_14_gram30_run32 := by decide +kernel

private theorem box27768_14_gram30_run : box27768_14_gram28_right.bind (run row27768Orientation.signs 59 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b04360729832763275328432803287a182a1a27173217021b4909540b365b065b06471547054b59381939053b4926472b3626352615260529832753282a1a2714251732153219250823052103210) = box27768_14_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b04360729832763275328432803287a182a1a27173217021b4909540b365b065b06471547054b59381939053b4926472b3626352615260529832753282a1a2714251732153219250823052103210 box27768_14_gram30_run0_eq (box27768_14_gram30_run32_eq)

def box27768_14_gram30 : Tree 12 := .close 59 0xb472b781b2818271b49082b6b176b285b265b065b084b7647154b59385938493b1938193b7838673b04360729832763275328432803287a182a1a27173217021b4909540b365b065b06471547054b59381939053b4926472b3626352615260529832753282a1a2714251732153219250823052103210
private theorem box27768_14_gram30_checked : box27768_14_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram30_run (by decide +kernel)

def box27768_14_gram28 : Tree 12 := .split 11 0x915480a391509540b264a05490534051423143509540 1 2 (68563656368651) box27768_14_gram29 box27768_14_gram30
private theorem box27768_14_gram28_checked : box27768_14_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram28_run box27768_14_gram28_left_eq box27768_14_gram28_right_eq box27768_14_gram29_checked box27768_14_gram30_checked

def box27768_14_gram26 : Tree 12 := .split 27 0xa3217154905363727532a2717321a0219540715492537532a27173217354a054a4527642753273514351a25142517521532152103210 0 5 (87908738490621) box27768_14_gram27 box27768_14_gram28
private theorem box27768_14_gram26_checked : box27768_14_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram26_run box27768_14_gram26_left_eq box27768_14_gram26_right_eq box27768_14_gram27_checked box27768_14_gram28_checked

private def box27768_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram25_right.bind (run row27768Orientation.signs 3 0xa271a2515210))).map Grid.toRows)
private def box27768_14_gram31_run0 : Option (Grid 12) := box27768_14_gram31_run0Rows.map Grid.ofRows
private theorem box27768_14_gram31_run0_eq : (box27768_14_gram25_right.bind (run row27768Orientation.signs 3 0xa271a2515210)) = box27768_14_gram31_run0 := by decide +kernel

private theorem box27768_14_gram31_run : box27768_14_gram25_right.bind (run row27768Orientation.signs 3 0xa271a2515210) = box27768_14_gram31_run0 :=
  box27768_14_gram31_run0_eq

private def box27768_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram31_run0 0 0 0 5 (87908738490621) false).map Grid.toRows)
private def box27768_14_gram31_left : Option (Grid 12) := box27768_14_gram31_leftRows.map Grid.ofRows
private theorem box27768_14_gram31_left_eq : splitChild? row27768Orientation.signs box27768_14_gram31_run0 0 0 0 5 (87908738490621) false = box27768_14_gram31_left := by decide +kernel

private def box27768_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram31_run0 0 0 0 5 (87908738490621) true).map Grid.toRows)
private def box27768_14_gram31_right : Option (Grid 12) := box27768_14_gram31_rightRows.map Grid.ofRows
private theorem box27768_14_gram31_right_eq : splitChild? row27768Orientation.signs box27768_14_gram31_run0 0 0 0 5 (87908738490621) true = box27768_14_gram31_right := by decide +kernel

private def box27768_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram31_left.bind (run row27768Orientation.signs 28 0x925091509540715492539053637275327321954071549053753273219540b2647354905373a2635240514231752143503250954053105210))).map Grid.toRows)
private def box27768_14_gram32_run0 : Option (Grid 12) := box27768_14_gram32_run0Rows.map Grid.ofRows
private theorem box27768_14_gram32_run0_eq : (box27768_14_gram31_left.bind (run row27768Orientation.signs 28 0x925091509540715492539053637275327321954071549053753273219540b2647354905373a2635240514231752143503250954053105210)) = box27768_14_gram32_run0 := by decide +kernel

private theorem box27768_14_gram32_run : box27768_14_gram31_left.bind (run row27768Orientation.signs 28 0x925091509540715492539053637275327321954071549053753273219540b2647354905373a2635240514231752143503250954053105210) = box27768_14_gram32_run0 :=
  box27768_14_gram32_run0_eq

private def box27768_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram32_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27768_14_gram32_left : Option (Grid 12) := box27768_14_gram32_leftRows.map Grid.ofRows
private theorem box27768_14_gram32_left_eq : splitChild? row27768Orientation.signs box27768_14_gram32_run0 0 0 1 2 (84477774012628) false = box27768_14_gram32_left := by decide +kernel

private def box27768_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram32_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27768_14_gram32_right : Option (Grid 12) := box27768_14_gram32_rightRows.map Grid.ofRows
private theorem box27768_14_gram32_right_eq : splitChild? row27768Orientation.signs box27768_14_gram32_run0 0 0 1 2 (84477774012628) true = box27768_14_gram32_right := by decide +kernel

private def box27768_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram32_left.bind (run row27768Orientation.signs 32 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532803287a182a1a2718271732170214350b264715470548193809392539053b492637263526052604298327632753282a1a2714251823173215321925052103210))).map Grid.toRows)
private def box27768_14_gram33_run0 : Option (Grid 12) := box27768_14_gram33_run0Rows.map Grid.ofRows
private theorem box27768_14_gram33_run0_eq : (box27768_14_gram32_left.bind (run row27768Orientation.signs 32 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532803287a182a1a2718271732170214350b264715470548193809392539053b492637263526052604298327632753282a1a2714251823173215321925052103210)) = box27768_14_gram33_run0 := by decide +kernel

private def box27768_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram33_run0.bind (run row27768Orientation.signs 32 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532))).map Grid.toRows)
private def box27768_14_gram33_run32 : Option (Grid 12) := box27768_14_gram33_run32Rows.map Grid.ofRows
private theorem box27768_14_gram33_run32_eq : (box27768_14_gram33_run0.bind (run row27768Orientation.signs 32 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532)) = box27768_14_gram33_run32 := by decide +kernel

private def box27768_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram33_run32.bind (run row27768Orientation.signs 16 0x826586b485938493983284328271b49098b6b065b084b593819386739053b043))).map Grid.toRows)
private def box27768_14_gram33_run64 : Option (Grid 12) := box27768_14_gram33_run64Rows.map Grid.ofRows
private theorem box27768_14_gram33_run64_eq : (box27768_14_gram33_run32.bind (run row27768Orientation.signs 16 0x826586b485938493983284328271b49098b6b065b084b593819386739053b043)) = box27768_14_gram33_run64 := by decide +kernel

private theorem box27768_14_gram33_run : box27768_14_gram32_left.bind (run row27768Orientation.signs 80 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532803287a182a1a2718271732170214350b264715470548193809392539053b492637263526052604298327632753282a1a2714251823173215321925052103210) = box27768_14_gram33_run64 :=
  run_from_eq row27768Orientation.signs 32 48 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532803287a182a1a2718271732170214350b264715470548193809392539053b492637263526052604298327632753282a1a2714251823173215321925052103210 box27768_14_gram33_run0_eq (run_from_eq row27768Orientation.signs 32 16 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532 box27768_14_gram33_run32_eq (box27768_14_gram33_run64_eq))

def box27768_14_gram33 : Tree 12 := .close 80 0x826586b485938493983284328271b49098b6b065b084b593819386739053b04363726072b362b052983276328432803287a1827173217021b4909650915096409540b28591547154b593859384938193b083827363726072b362b06298327532803287a182a1a2718271732170214350b264715470548193809392539053b492637263526052604298327632753282a1a2714251823173215321925052103210
private theorem box27768_14_gram33_checked : box27768_14_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram33_run (by decide +kernel)

private def box27768_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram32_right.bind (run row27768Orientation.signs 32 0x86b996b898b696b486739832763287a182a1a2717321b490965064509540b0647154819392539053b492b0626352605260429832753282a1a271425182317321532152103210))).map Grid.toRows)
private def box27768_14_gram34_run0 : Option (Grid 12) := box27768_14_gram34_run0Rows.map Grid.ofRows
private theorem box27768_14_gram34_run0_eq : (box27768_14_gram32_right.bind (run row27768Orientation.signs 32 0x86b996b898b696b486739832763287a182a1a2717321b490965064509540b0647154819392539053b492b0626352605260429832753282a1a271425182317321532152103210)) = box27768_14_gram34_run0 := by decide +kernel

private def box27768_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram34_run0.bind (run row27768Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27768_14_gram34_run32 : Option (Grid 12) := box27768_14_gram34_run32Rows.map Grid.ofRows
private theorem box27768_14_gram34_run32_eq : (box27768_14_gram34_run0.bind (run row27768Orientation.signs 3 0x86b996b898b6)) = box27768_14_gram34_run32 := by decide +kernel

private theorem box27768_14_gram34_run : box27768_14_gram32_right.bind (run row27768Orientation.signs 35 0x86b996b898b696b486739832763287a182a1a2717321b490965064509540b0647154819392539053b492b0626352605260429832753282a1a271425182317321532152103210) = box27768_14_gram34_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x86b996b898b696b486739832763287a182a1a2717321b490965064509540b0647154819392539053b492b0626352605260429832753282a1a271425182317321532152103210 box27768_14_gram34_run0_eq (box27768_14_gram34_run32_eq)

def box27768_14_gram34 : Tree 12 := .close 35 0x86b996b898b696b486739832763287a182a1a2717321b490965064509540b0647154819392539053b492b0626352605260429832753282a1a271425182317321532152103210
private theorem box27768_14_gram34_checked : box27768_14_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram34_run (by decide +kernel)

def box27768_14_gram32 : Tree 12 := .split 28 0x925091509540715492539053637275327321954071549053753273219540b2647354905373a2635240514231752143503250954053105210 1 2 (84477774012628) box27768_14_gram33 box27768_14_gram34
private theorem box27768_14_gram32_checked : box27768_14_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram32_run box27768_14_gram32_left_eq box27768_14_gram32_right_eq box27768_14_gram33_checked box27768_14_gram34_checked

private def box27768_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram31_right.bind (run row27768Orientation.signs 32 0xb490925091509540b06491549053b49095409253905395409053b492b062645043509250954063207394b264b0649253905360529742604242514051423143509250954053105210))).map Grid.toRows)
private def box27768_14_gram35_run0 : Option (Grid 12) := box27768_14_gram35_run0Rows.map Grid.ofRows
private theorem box27768_14_gram35_run0_eq : (box27768_14_gram31_right.bind (run row27768Orientation.signs 32 0xb490925091509540b06491549053b49095409253905395409053b492b062645043509250954063207394b264b0649253905360529742604242514051423143509250954053105210)) = box27768_14_gram35_run0 := by decide +kernel

private def box27768_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram35_run0.bind (run row27768Orientation.signs 4 0xb490925091509540))).map Grid.toRows)
private def box27768_14_gram35_run32 : Option (Grid 12) := box27768_14_gram35_run32Rows.map Grid.ofRows
private theorem box27768_14_gram35_run32_eq : (box27768_14_gram35_run0.bind (run row27768Orientation.signs 4 0xb490925091509540)) = box27768_14_gram35_run32 := by decide +kernel

private theorem box27768_14_gram35_run : box27768_14_gram31_right.bind (run row27768Orientation.signs 36 0xb490925091509540b06491549053b49095409253905395409053b492b062645043509250954063207394b264b0649253905360529742604242514051423143509250954053105210) = box27768_14_gram35_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0xb490925091509540b06491549053b49095409253905395409053b492b062645043509250954063207394b264b0649253905360529742604242514051423143509250954053105210 box27768_14_gram35_run0_eq (box27768_14_gram35_run32_eq)

private def box27768_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram35_run32 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27768_14_gram35_left : Option (Grid 12) := box27768_14_gram35_leftRows.map Grid.ofRows
private theorem box27768_14_gram35_left_eq : splitChild? row27768Orientation.signs box27768_14_gram35_run32 0 0 1 2 (84477774012628) false = box27768_14_gram35_left := by decide +kernel

private def box27768_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram35_run32 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27768_14_gram35_right : Option (Grid 12) := box27768_14_gram35_rightRows.map Grid.ofRows
private theorem box27768_14_gram35_right_eq : splitChild? row27768Orientation.signs box27768_14_gram35_run32 0 0 1 2 (84477774012628) true = box27768_14_gram35_right := by decide +kernel

private def box27768_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram35_left.bind (run row27768Orientation.signs 32 0x862186b982b996b898b6b29696b48193867382739832763287a182a1a2717321b4909650b064715492539053b062635261526052753282317321532152103210))).map Grid.toRows)
private def box27768_14_gram36_run0 : Option (Grid 12) := box27768_14_gram36_run0Rows.map Grid.ofRows
private theorem box27768_14_gram36_run0_eq : (box27768_14_gram35_left.bind (run row27768Orientation.signs 32 0x862186b982b996b898b6b29696b48193867382739832763287a182a1a2717321b4909650b064715492539053b062635261526052753282317321532152103210)) = box27768_14_gram36_run0 := by decide +kernel

private theorem box27768_14_gram36_run : box27768_14_gram35_left.bind (run row27768Orientation.signs 32 0x862186b982b996b898b6b29696b48193867382739832763287a182a1a2717321b4909650b064715492539053b062635261526052753282317321532152103210) = box27768_14_gram36_run0 :=
  box27768_14_gram36_run0_eq

def box27768_14_gram36 : Tree 12 := .close 32 0x862186b982b996b898b6b29696b48193867382739832763287a182a1a2717321b4909650b064715492539053b062635261526052753282317321532152103210
private theorem box27768_14_gram36_checked : box27768_14_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram36_run (by decide +kernel)

private def box27768_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram35_right.bind (run row27768Orientation.signs 32 0x82b992b898b682b6b29696b4b2838673827392539832763287a182a1a27182717321b4909650645063509540b3407194b064975392539053b062635260529742b34260427532425182317321532152103210))).map Grid.toRows)
private def box27768_14_gram37_run0 : Option (Grid 12) := box27768_14_gram37_run0Rows.map Grid.ofRows
private theorem box27768_14_gram37_run0_eq : (box27768_14_gram35_right.bind (run row27768Orientation.signs 32 0x82b992b898b682b6b29696b4b2838673827392539832763287a182a1a27182717321b4909650645063509540b3407194b064975392539053b062635260529742b34260427532425182317321532152103210)) = box27768_14_gram37_run0 := by decide +kernel

private def box27768_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram37_run0.bind (run row27768Orientation.signs 9 0x82b992b898b682b6b29696b4b28386738273))).map Grid.toRows)
private def box27768_14_gram37_run32 : Option (Grid 12) := box27768_14_gram37_run32Rows.map Grid.ofRows
private theorem box27768_14_gram37_run32_eq : (box27768_14_gram37_run0.bind (run row27768Orientation.signs 9 0x82b992b898b682b6b29696b4b28386738273)) = box27768_14_gram37_run32 := by decide +kernel

private theorem box27768_14_gram37_run : box27768_14_gram35_right.bind (run row27768Orientation.signs 41 0x82b992b898b682b6b29696b4b2838673827392539832763287a182a1a27182717321b4909650645063509540b3407194b064975392539053b062635260529742b34260427532425182317321532152103210) = box27768_14_gram37_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x82b992b898b682b6b29696b4b2838673827392539832763287a182a1a27182717321b4909650645063509540b3407194b064975392539053b062635260529742b34260427532425182317321532152103210 box27768_14_gram37_run0_eq (box27768_14_gram37_run32_eq)

def box27768_14_gram37 : Tree 12 := .close 41 0x82b992b898b682b6b29696b4b2838673827392539832763287a182a1a27182717321b4909650645063509540b3407194b064975392539053b062635260529742b34260427532425182317321532152103210
private theorem box27768_14_gram37_checked : box27768_14_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram37_run (by decide +kernel)

def box27768_14_gram35 : Tree 12 := .split 36 0xb490925091509540b06491549053b49095409253905395409053b492b062645043509250954063207394b264b0649253905360529742604242514051423143509250954053105210 1 2 (84477774012628) box27768_14_gram36 box27768_14_gram37
private theorem box27768_14_gram35_checked : box27768_14_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram35_run box27768_14_gram35_left_eq box27768_14_gram35_right_eq box27768_14_gram36_checked box27768_14_gram37_checked

def box27768_14_gram31 : Tree 12 := .split 3 0xa271a2515210 0 5 (87908738490621) box27768_14_gram32 box27768_14_gram35
private theorem box27768_14_gram31_checked : box27768_14_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram31_run box27768_14_gram31_left_eq box27768_14_gram31_right_eq box27768_14_gram32_checked box27768_14_gram35_checked

def box27768_14_gram25 : Tree 12 := .split 2 0xa0324051 1 2 (76520715190640) box27768_14_gram26 box27768_14_gram31
theorem box27768_14_gram25_checked : box27768_14_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram25_run box27768_14_gram25_left_eq box27768_14_gram25_right_eq box27768_14_gram26_checked box27768_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
