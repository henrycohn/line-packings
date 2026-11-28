module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08.Bounds

/-! # Gram checks for row 27768 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram6_left.bind (run row27768Orientation.signs 10 0x632082a773a27642a27140515021325082105210))).map Grid.toRows)
private def box27768_8_gram7_run0 : Option (Grid 12) := box27768_8_gram7_run0Rows.map Grid.ofRows
private theorem box27768_8_gram7_run0_eq : (box27768_8_gram6_left.bind (run row27768Orientation.signs 10 0x632082a773a27642a27140515021325082105210)) = box27768_8_gram7_run0 := by decide +kernel

private theorem box27768_8_gram7_run : box27768_8_gram6_left.bind (run row27768Orientation.signs 10 0x632082a773a27642a27140515021325082105210) = box27768_8_gram7_run0 :=
  box27768_8_gram7_run0_eq

private def box27768_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram7_run0 0 0 0 5 (95381888415088) false).map Grid.toRows)
private def box27768_8_gram7_left : Option (Grid 12) := box27768_8_gram7_leftRows.map Grid.ofRows
private theorem box27768_8_gram7_left_eq : splitChild? row27768Orientation.signs box27768_8_gram7_run0 0 0 0 5 (95381888415088) false = box27768_8_gram7_left := by decide +kernel

private def box27768_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram7_run0 0 0 0 5 (95381888415088) true).map Grid.toRows)
private def box27768_8_gram7_right : Option (Grid 12) := box27768_8_gram7_rightRows.map Grid.ofRows
private theorem box27768_8_gram7_right_eq : splitChild? row27768Orientation.signs box27768_8_gram7_run0 0 0 0 5 (95381888415088) true = box27768_8_gram7_right := by decide +kernel

private def box27768_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram7_left.bind (run row27768Orientation.signs 32 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a57364b26471548593a6539253905364726372a3526352a152605276429832753282a1a2714251405185217521a321732153215021435092503250215095405210))).map Grid.toRows)
private def box27768_8_gram8_run0 : Option (Grid 12) := box27768_8_gram8_run0Rows.map Grid.ofRows
private theorem box27768_8_gram8_run0_eq : (box27768_8_gram7_left.bind (run row27768Orientation.signs 32 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a57364b26471548593a6539253905364726372a3526352a152605276429832753282a1a2714251405185217521a321732153215021435092503250215095405210)) = box27768_8_gram8_run0 := by decide +kernel

private def box27768_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram8_run0.bind (run row27768Orientation.signs 22 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a5))).map Grid.toRows)
private def box27768_8_gram8_run32 : Option (Grid 12) := box27768_8_gram8_run32Rows.map Grid.ofRows
private theorem box27768_8_gram8_run32_eq : (box27768_8_gram8_run0.bind (run row27768Orientation.signs 22 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a5)) = box27768_8_gram8_run32 := by decide +kernel

private theorem box27768_8_gram8_run : box27768_8_gram7_left.bind (run row27768Orientation.signs 54 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a57364b26471548593a6539253905364726372a3526352a152605276429832753282a1a2714251405185217521a321732153215021435092503250215095405210) = box27768_8_gram8_run32 :=
  run_from_eq row27768Orientation.signs 32 22 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a57364b26471548593a6539253905364726372a3526352a152605276429832753282a1a2714251405185217521a321732153215021435092503250215095405210 box27768_8_gram8_run0_eq (box27768_8_gram8_run32_eq)

def box27768_8_gram8 : Tree 12 := .close 54 0x98b686a5965485939853a65385a264726372a3529832763282a1a27142517321532121509640954082b686a57364b26471548593a6539253905364726372a3526352a152605276429832753282a1a2714251405185217521a321732153215021435092503250215095405210
private theorem box27768_8_gram8_checked : box27768_8_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram8_run (by decide +kernel)

private def box27768_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram7_right.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_8_gram9_run0 : Option (Grid 12) := box27768_8_gram9_run0Rows.map Grid.ofRows
private theorem box27768_8_gram9_run0_eq : (box27768_8_gram7_right.bind (run row27768Orientation.signs 1 0x4051)) = box27768_8_gram9_run0 := by decide +kernel

private theorem box27768_8_gram9_run : box27768_8_gram7_right.bind (run row27768Orientation.signs 1 0x4051) = box27768_8_gram9_run0 :=
  box27768_8_gram9_run0_eq

private def box27768_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram9_run0 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27768_8_gram9_left : Option (Grid 12) := box27768_8_gram9_leftRows.map Grid.ofRows
private theorem box27768_8_gram9_left_eq : splitChild? row27768Orientation.signs box27768_8_gram9_run0 0 0 1 2 (38552507010269) false = box27768_8_gram9_left := by decide +kernel

private def box27768_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram9_run0 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27768_8_gram9_right : Option (Grid 12) := box27768_8_gram9_rightRows.map Grid.ofRows
private theorem box27768_8_gram9_right_eq : splitChild? row27768Orientation.signs box27768_8_gram9_run0 0 0 1 2 (38552507010269) true = box27768_8_gram9_right := by decide +kernel

private def box27768_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_8_gram10_run0 : Option (Grid 12) := box27768_8_gram10_run0Rows.map Grid.ofRows
private theorem box27768_8_gram10_run0_eq : (box27768_8_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_8_gram10_run0 := by decide +kernel

private theorem box27768_8_gram10_run : box27768_8_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_8_gram10_run0 :=
  box27768_8_gram10_run0_eq

def box27768_8_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27768_8_gram10_checked : box27768_8_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram10_run (by decide +kernel)

private def box27768_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram9_right.bind (run row27768Orientation.signs 9 0xa3218021b264905382a1a271425153213210))).map Grid.toRows)
private def box27768_8_gram11_run0 : Option (Grid 12) := box27768_8_gram11_run0Rows.map Grid.ofRows
private theorem box27768_8_gram11_run0_eq : (box27768_8_gram9_right.bind (run row27768Orientation.signs 9 0xa3218021b264905382a1a271425153213210)) = box27768_8_gram11_run0 := by decide +kernel

private theorem box27768_8_gram11_run : box27768_8_gram9_right.bind (run row27768Orientation.signs 9 0xa3218021b264905382a1a271425153213210) = box27768_8_gram11_run0 :=
  box27768_8_gram11_run0_eq

private def box27768_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram11_run0 0 0 0 5 (106107705682251) false).map Grid.toRows)
private def box27768_8_gram11_left : Option (Grid 12) := box27768_8_gram11_leftRows.map Grid.ofRows
private theorem box27768_8_gram11_left_eq : splitChild? row27768Orientation.signs box27768_8_gram11_run0 0 0 0 5 (106107705682251) false = box27768_8_gram11_left := by decide +kernel

private def box27768_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram11_run0 0 0 0 5 (106107705682251) true).map Grid.toRows)
private def box27768_8_gram11_right : Option (Grid 12) := box27768_8_gram11_rightRows.map Grid.ofRows
private theorem box27768_8_gram11_right_eq : splitChild? row27768Orientation.signs box27768_8_gram11_run0 0 0 0 5 (106107705682251) true = box27768_8_gram11_right := by decide +kernel

private def box27768_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram11_left.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a2717521732191509640864095409130b3a8b26471548493a9839253905364726372a3526352a1526052983275328432425140517521a3217321532143509250325095405210))).map Grid.toRows)
private def box27768_8_gram12_run0 : Option (Grid 12) := box27768_8_gram12_run0Rows.map Grid.ofRows
private theorem box27768_8_gram12_run0_eq : (box27768_8_gram11_left.bind (run row27768Orientation.signs 32 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a2717521732191509640864095409130b3a8b26471548493a9839253905364726372a3526352a1526052983275328432425140517521a3217321532143509250325095405210)) = box27768_8_gram12_run0 := by decide +kernel

private def box27768_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram12_run0.bind (run row27768Orientation.signs 26 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a27175217321))).map Grid.toRows)
private def box27768_8_gram12_run32 : Option (Grid 12) := box27768_8_gram12_run32Rows.map Grid.ofRows
private theorem box27768_8_gram12_run32_eq : (box27768_8_gram12_run0.bind (run row27768Orientation.signs 26 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a27175217321)) = box27768_8_gram12_run32 := by decide +kernel

private theorem box27768_8_gram12_run : box27768_8_gram11_left.bind (run row27768Orientation.signs 58 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a2717521732191509640864095409130b3a8b26471548493a9839253905364726372a3526352a1526052983275328432425140517521a3217321532143509250325095405210) = box27768_8_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 26 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a2717521732191509640864095409130b3a8b26471548493a9839253905364726372a3526352a1526052983275328432425140517521a3217321532143509250325095405210 box27768_8_gram12_run0_eq (box27768_8_gram12_run32_eq)

def box27768_8_gram12 : Tree 12 := .close 58 0xb5636372b3627632b532b281732163b9b3a882b682a57154b5938593b1938193ba926372b362a952a35276327532a2717521732191509640864095409130b3a8b26471548493a9839253905364726372a3526352a1526052983275328432425140517521a3217321532143509250325095405210
private theorem box27768_8_gram12_checked : box27768_8_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram12_run (by decide +kernel)

private def box27768_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram11_right.bind (run row27768Orientation.signs 17 0x9154905395408493a983905398329540925390539540905343509150405195405310))).map Grid.toRows)
private def box27768_8_gram13_run0 : Option (Grid 12) := box27768_8_gram13_run0Rows.map Grid.ofRows
private theorem box27768_8_gram13_run0_eq : (box27768_8_gram11_right.bind (run row27768Orientation.signs 17 0x9154905395408493a983905398329540925390539540905343509150405195405310)) = box27768_8_gram13_run0 := by decide +kernel

private theorem box27768_8_gram13_run : box27768_8_gram11_right.bind (run row27768Orientation.signs 17 0x9154905395408493a983905398329540925390539540905343509150405195405310) = box27768_8_gram13_run0 :=
  box27768_8_gram13_run0_eq

private def box27768_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram13_run0 0 0 1 2 (46713243316357) false).map Grid.toRows)
private def box27768_8_gram13_left : Option (Grid 12) := box27768_8_gram13_leftRows.map Grid.ofRows
private theorem box27768_8_gram13_left_eq : splitChild? row27768Orientation.signs box27768_8_gram13_run0 0 0 1 2 (46713243316357) false = box27768_8_gram13_left := by decide +kernel

private def box27768_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_8_gram13_run0 0 0 1 2 (46713243316357) true).map Grid.toRows)
private def box27768_8_gram13_right : Option (Grid 12) := box27768_8_gram13_rightRows.map Grid.ofRows
private theorem box27768_8_gram13_right_eq : splitChild? row27768Orientation.signs box27768_8_gram13_run0 0 0 1 2 (46713243316357) true = box27768_8_gram13_right := by decide +kernel

private def box27768_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram13_left.bind (run row27768Orientation.signs 32 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b264965471546154b193925390538643ba92647263726072b162a952a3526352a15261526052704275328432703282a1a2714251923176217521732153219540612052103210))).map Grid.toRows)
private def box27768_8_gram14_run0 : Option (Grid 12) := box27768_8_gram14_run0Rows.map Grid.ofRows
private theorem box27768_8_gram14_run0_eq : (box27768_8_gram13_left.bind (run row27768Orientation.signs 32 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b264965471546154b193925390538643ba92647263726072b162a952a3526352a15261526052704275328432703282a1a2714251923176217521732153219540612052103210)) = box27768_8_gram14_run0 := by decide +kernel

private def box27768_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram14_run0.bind (run row27768Orientation.signs 31 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b26496547154))).map Grid.toRows)
private def box27768_8_gram14_run32 : Option (Grid 12) := box27768_8_gram14_run32Rows.map Grid.ofRows
private theorem box27768_8_gram14_run32_eq : (box27768_8_gram14_run0.bind (run row27768Orientation.signs 31 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b26496547154)) = box27768_8_gram14_run32 := by decide +kernel

private theorem box27768_8_gram14_run : box27768_8_gram13_left.bind (run row27768Orientation.signs 63 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b264965471546154b193925390538643ba92647263726072b162a952a3526352a15261526052704275328432703282a1a2714251923176217521732153219540612052103210) = box27768_8_gram14_run32 :=
  run_from_eq row27768Orientation.signs 32 31 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b264965471546154b193925390538643ba92647263726072b162a952a3526352a15261526052704275328432703282a1a2714251923176217521732153219540612052103210 box27768_8_gram14_run0_eq (box27768_8_gram14_run32_eq)

def box27768_8_gram14 : Tree 12 := .close 63 0x4098849798b697b6847686a58593b7839053b792b36297429832803287a182a1b281a2718271a62176217321964095406340b3a882b69764b264965471546154b193925390538643ba92647263726072b162a952a3526352a15261526052704275328432703282a1a2714251923176217521732153219540612052103210
private theorem box27768_8_gram14_checked : box27768_8_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_8_gram14_run (by decide +kernel)

private def box27768_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram13_right.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593b193ba83b783b362a152b34287a1b281a2718271a621762173216321b4909540b3a87154b0839053b4926472b162b062615260527532a27142519231a321732153218021821052103210))).map Grid.toRows)
private def box27768_8_gram15_run0 : Option (Grid 12) := box27768_8_gram15_run0Rows.map Grid.ofRows
private theorem box27768_8_gram15_run0_eq : (box27768_8_gram13_right.bind (run row27768Orientation.signs 32 0xb1a8b176ba65b764b593b193ba83b783b362a152b34287a1b281a2718271a621762173216321b4909540b3a87154b0839053b4926472b162b062615260527532a27142519231a321732153218021821052103210)) = box27768_8_gram15_run0 := by decide +kernel

private def box27768_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_8_gram15_run0.bind (run row27768Orientation.signs 10 0xb1a8b176ba65b764b593b193ba83b783b362a152))).map Grid.toRows)
private def box27768_8_gram15_run32 : Option (Grid 12) := box27768_8_gram15_run32Rows.map Grid.ofRows
private theorem box27768_8_gram15_run32_eq : (box27768_8_gram15_run0.bind (run row27768Orientation.signs 10 0xb1a8b176ba65b764b593b193ba83b783b362a152)) = box27768_8_gram15_run32 := by decide +kernel

private theorem box27768_8_gram15_run : box27768_8_gram13_right.bind (run row27768Orientation.signs 42 0xb1a8b176ba65b764b593b193ba83b783b362a152b34287a1b281a2718271a621762173216321b4909540b3a87154b0839053b4926472b162b062615260527532a27142519231a321732153218021821052103210) = box27768_8_gram15_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0xb1a8b176ba65b764b593b193ba83b783b362a152b34287a1b281a2718271a621762173216321b4909540b3a87154b0839053b4926472b162b062615260527532a27142519231a321732153218021821052103210 box27768_8_gram15_run0_eq (box27768_8_gram15_run32_eq)

def box27768_8_gram15 : Tree 12 := .close 42 0xb1a8b176ba65b764b593b193ba83b783b362a152b34287a1b281a2718271a621762173216321b4909540b3a87154b0839053b4926472b162b062615260527532a27142519231a321732153218021821052103210
private theorem box27768_8_gram15_checked : box27768_8_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_8_gram15_run (by decide +kernel)

def box27768_8_gram13 : Tree 12 := .split 17 0x9154905395408493a983905398329540925390539540905343509150405195405310 1 2 (46713243316357) box27768_8_gram14 box27768_8_gram15
private theorem box27768_8_gram13_checked : box27768_8_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram13_run box27768_8_gram13_left_eq box27768_8_gram13_right_eq box27768_8_gram14_checked box27768_8_gram15_checked

def box27768_8_gram11 : Tree 12 := .split 9 0xa3218021b264905382a1a271425153213210 0 5 (106107705682251) box27768_8_gram12 box27768_8_gram13
private theorem box27768_8_gram11_checked : box27768_8_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram11_run box27768_8_gram11_left_eq box27768_8_gram11_right_eq box27768_8_gram12_checked box27768_8_gram13_checked

def box27768_8_gram9 : Tree 12 := .split 1 0x4051 1 2 (38552507010269) box27768_8_gram10 box27768_8_gram11
private theorem box27768_8_gram9_checked : box27768_8_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27768_8_gram9_run box27768_8_gram9_left_eq box27768_8_gram9_right_eq box27768_8_gram10_checked box27768_8_gram11_checked

def box27768_8_gram7 : Tree 12 := .split 10 0x632082a773a27642a27140515021325082105210 0 5 (95381888415088) box27768_8_gram8 box27768_8_gram9
theorem box27768_8_gram7_checked : box27768_8_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27768_8_gram7_run box27768_8_gram7_left_eq box27768_8_gram7_right_eq box27768_8_gram8_checked box27768_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
