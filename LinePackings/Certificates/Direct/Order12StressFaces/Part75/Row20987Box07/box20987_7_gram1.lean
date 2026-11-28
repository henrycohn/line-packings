module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.Bounds

/-! # Gram checks for row 20987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram0_left.bind (run row20987Orientation.signs 14 0x5410502121303210b073215321303210215321303210215321303210))).map Grid.toRows)
private def box20987_7_gram1_run0 : Option (Grid 12) := box20987_7_gram1_run0Rows.map Grid.ofRows
private theorem box20987_7_gram1_run0_eq : (box20987_7_gram0_left.bind (run row20987Orientation.signs 14 0x5410502121303210b073215321303210215321303210215321303210)) = box20987_7_gram1_run0 := by decide +kernel

private theorem box20987_7_gram1_run : box20987_7_gram0_left.bind (run row20987Orientation.signs 14 0x5410502121303210b073215321303210215321303210215321303210) = box20987_7_gram1_run0 :=
  box20987_7_gram1_run0_eq

private def box20987_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram1_run0 0 0 0 11 (-10378082461936) false).map Grid.toRows)
private def box20987_7_gram1_left : Option (Grid 12) := box20987_7_gram1_leftRows.map Grid.ofRows
private theorem box20987_7_gram1_left_eq : splitChild? row20987Orientation.signs box20987_7_gram1_run0 0 0 0 11 (-10378082461936) false = box20987_7_gram1_left := by decide +kernel

private def box20987_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram1_run0 0 0 0 11 (-10378082461936) true).map Grid.toRows)
private def box20987_7_gram1_right : Option (Grid 12) := box20987_7_gram1_rightRows.map Grid.ofRows
private theorem box20987_7_gram1_right_eq : splitChild? row20987Orientation.signs box20987_7_gram1_run0 0 0 0 11 (-10378082461936) true = box20987_7_gram1_right := by decide +kernel

private def box20987_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_7_gram2_run0 : Option (Grid 12) := box20987_7_gram2_run0Rows.map Grid.ofRows
private theorem box20987_7_gram2_run0_eq : (box20987_7_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_7_gram2_run0 := by decide +kernel

private theorem box20987_7_gram2_run : box20987_7_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_7_gram2_run0 :=
  box20987_7_gram2_run0_eq

def box20987_7_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_7_gram2_checked : box20987_7_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram2_run (by decide +kernel)

private def box20987_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram1_right.bind (run row20987Orientation.signs 1 0xb340))).map Grid.toRows)
private def box20987_7_gram3_run0 : Option (Grid 12) := box20987_7_gram3_run0Rows.map Grid.ofRows
private theorem box20987_7_gram3_run0_eq : (box20987_7_gram1_right.bind (run row20987Orientation.signs 1 0xb340)) = box20987_7_gram3_run0 := by decide +kernel

private theorem box20987_7_gram3_run : box20987_7_gram1_right.bind (run row20987Orientation.signs 1 0xb340) = box20987_7_gram3_run0 :=
  box20987_7_gram3_run0_eq

private def box20987_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram3_run0 0 0 0 7 (78598446219457) false).map Grid.toRows)
private def box20987_7_gram3_left : Option (Grid 12) := box20987_7_gram3_leftRows.map Grid.ofRows
private theorem box20987_7_gram3_left_eq : splitChild? row20987Orientation.signs box20987_7_gram3_run0 0 0 0 7 (78598446219457) false = box20987_7_gram3_left := by decide +kernel

private def box20987_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram3_run0 0 0 0 7 (78598446219457) true).map Grid.toRows)
private def box20987_7_gram3_right : Option (Grid 12) := box20987_7_gram3_rightRows.map Grid.ofRows
private theorem box20987_7_gram3_right_eq : splitChild? row20987Orientation.signs box20987_7_gram3_run0 0 0 0 7 (78598446219457) true = box20987_7_gram3_right := by decide +kernel

private def box20987_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_7_gram4_run0 : Option (Grid 12) := box20987_7_gram4_run0Rows.map Grid.ofRows
private theorem box20987_7_gram4_run0_eq : (box20987_7_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_7_gram4_run0 := by decide +kernel

private theorem box20987_7_gram4_run : box20987_7_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_7_gram4_run0 :=
  box20987_7_gram4_run0_eq

def box20987_7_gram4 : Tree 12 := .close 3 0x754154707130
private theorem box20987_7_gram4_checked : box20987_7_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram4_run (by decide +kernel)

private def box20987_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640))).map Grid.toRows)
private def box20987_7_gram5_run0 : Option (Grid 12) := box20987_7_gram5_run0Rows.map Grid.ofRows
private theorem box20987_7_gram5_run0_eq : (box20987_7_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640)) = box20987_7_gram5_run0 := by decide +kernel

private theorem box20987_7_gram5_run : box20987_7_gram3_right.bind (run row20987Orientation.signs 3 0xb57373647640) = box20987_7_gram5_run0 :=
  box20987_7_gram5_run0_eq

private def box20987_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram5_run0 0 0 0 11 (25808807743087) false).map Grid.toRows)
private def box20987_7_gram5_left : Option (Grid 12) := box20987_7_gram5_leftRows.map Grid.ofRows
private theorem box20987_7_gram5_left_eq : splitChild? row20987Orientation.signs box20987_7_gram5_run0 0 0 0 11 (25808807743087) false = box20987_7_gram5_left := by decide +kernel

private def box20987_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram5_run0 0 0 0 11 (25808807743087) true).map Grid.toRows)
private def box20987_7_gram5_right : Option (Grid 12) := box20987_7_gram5_rightRows.map Grid.ofRows
private theorem box20987_7_gram5_right_eq : splitChild? row20987Orientation.signs box20987_7_gram5_run0 0 0 0 11 (25808807743087) true = box20987_7_gram5_right := by decide +kernel

private def box20987_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram5_left.bind (run row20987Orientation.signs 10 0x70b394b1b340b14075b991b5b475b540b430b130))).map Grid.toRows)
private def box20987_7_gram6_run0 : Option (Grid 12) := box20987_7_gram6_run0Rows.map Grid.ofRows
private theorem box20987_7_gram6_run0_eq : (box20987_7_gram5_left.bind (run row20987Orientation.signs 10 0x70b394b1b340b14075b991b5b475b540b430b130)) = box20987_7_gram6_run0 := by decide +kernel

private theorem box20987_7_gram6_run : box20987_7_gram5_left.bind (run row20987Orientation.signs 10 0x70b394b1b340b14075b991b5b475b540b430b130) = box20987_7_gram6_run0 :=
  box20987_7_gram6_run0_eq

private def box20987_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram6_run0 0 0 0 7 (104707930886852) false).map Grid.toRows)
private def box20987_7_gram6_left : Option (Grid 12) := box20987_7_gram6_leftRows.map Grid.ofRows
private theorem box20987_7_gram6_left_eq : splitChild? row20987Orientation.signs box20987_7_gram6_run0 0 0 0 7 (104707930886852) false = box20987_7_gram6_left := by decide +kernel

private def box20987_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram6_run0 0 0 0 7 (104707930886852) true).map Grid.toRows)
private def box20987_7_gram6_right : Option (Grid 12) := box20987_7_gram6_rightRows.map Grid.ofRows
private theorem box20987_7_gram6_right_eq : splitChild? row20987Orientation.signs box20987_7_gram6_run0 0 0 0 7 (104707930886852) true = box20987_7_gram6_right := by decide +kernel

private def box20987_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram6_left.bind (run row20987Orientation.signs 32 0x93a69675a37593756574a7649354735465436372537197b094b0764063407140a5b975b990b797b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b4707640734071407130))).map Grid.toRows)
private def box20987_7_gram7_run0 : Option (Grid 12) := box20987_7_gram7_run0Rows.map Grid.ofRows
private theorem box20987_7_gram7_run0_eq : (box20987_7_gram6_left.bind (run row20987Orientation.signs 32 0x93a69675a37593756574a7649354735465436372537197b094b0764063407140a5b975b990b797b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b4707640734071407130)) = box20987_7_gram7_run0 := by decide +kernel

private def box20987_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram7_run0.bind (run row20987Orientation.signs 14 0x93a69675a37593756574a7649354735465436372537197b094b07640))).map Grid.toRows)
private def box20987_7_gram7_run32 : Option (Grid 12) := box20987_7_gram7_run32Rows.map Grid.ofRows
private theorem box20987_7_gram7_run32_eq : (box20987_7_gram7_run0.bind (run row20987Orientation.signs 14 0x93a69675a37593756574a7649354735465436372537197b094b07640)) = box20987_7_gram7_run32 := by decide +kernel

private theorem box20987_7_gram7_run : box20987_7_gram6_left.bind (run row20987Orientation.signs 46 0x93a69675a37593756574a7649354735465436372537197b094b0764063407140a5b975b990b797b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b4707640734071407130) = box20987_7_gram7_run32 :=
  run_from_eq row20987Orientation.signs 32 14 0x93a69675a37593756574a7649354735465436372537197b094b0764063407140a5b975b990b797b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b4707640734071407130 box20987_7_gram7_run0_eq (box20987_7_gram7_run32_eq)

def box20987_7_gram7 : Tree 12 := .close 46 0x93a69675a37593756574a7649354735465436372537197b094b0764063407140a5b975b990b797b57354715490547054b573605294b190515341504165705470b54075405410947591756574507454717541b4707640734071407130
private theorem box20987_7_gram7_checked : box20987_7_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram7_run (by decide +kernel)

private def box20987_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram6_right.bind (run row20987Orientation.signs 32 0x40b994b790b7905450b3b5739753753294b154715371905132b0b370b2707140b430b130713093b894b791b5917593b470b3b573b073713273b032b0b470b370b270))).map Grid.toRows)
private def box20987_7_gram8_run0 : Option (Grid 12) := box20987_7_gram8_run0Rows.map Grid.ofRows
private theorem box20987_7_gram8_run0_eq : (box20987_7_gram6_right.bind (run row20987Orientation.signs 32 0x40b994b790b7905450b3b5739753753294b154715371905132b0b370b2707140b430b130713093b894b791b5917593b470b3b573b073713273b032b0b470b370b270)) = box20987_7_gram8_run0 := by decide +kernel

private def box20987_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram8_run0.bind (run row20987Orientation.signs 1 0x40b9))).map Grid.toRows)
private def box20987_7_gram8_run32 : Option (Grid 12) := box20987_7_gram8_run32Rows.map Grid.ofRows
private theorem box20987_7_gram8_run32_eq : (box20987_7_gram8_run0.bind (run row20987Orientation.signs 1 0x40b9)) = box20987_7_gram8_run32 := by decide +kernel

private theorem box20987_7_gram8_run : box20987_7_gram6_right.bind (run row20987Orientation.signs 33 0x40b994b790b7905450b3b5739753753294b154715371905132b0b370b2707140b430b130713093b894b791b5917593b470b3b573b073713273b032b0b470b370b270) = box20987_7_gram8_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0x40b994b790b7905450b3b5739753753294b154715371905132b0b370b2707140b430b130713093b894b791b5917593b470b3b573b073713273b032b0b470b370b270 box20987_7_gram8_run0_eq (box20987_7_gram8_run32_eq)

def box20987_7_gram8 : Tree 12 := .close 33 0x40b994b790b7905450b3b5739753753294b154715371905132b0b370b2707140b430b130713093b894b791b5917593b470b3b573b073713273b032b0b470b370b270
private theorem box20987_7_gram8_checked : box20987_7_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram8_run (by decide +kernel)

def box20987_7_gram6 : Tree 12 := .split 10 0x70b394b1b340b14075b991b5b475b540b430b130 0 7 (104707930886852) box20987_7_gram7 box20987_7_gram8
private theorem box20987_7_gram6_checked : box20987_7_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram6_run box20987_7_gram6_left_eq box20987_7_gram6_right_eq box20987_7_gram7_checked box20987_7_gram8_checked

private theorem box20987_7_gram9_run : box20987_7_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram5_right

private def box20987_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram5_right 0 0 0 7 (105129561647180) false).map Grid.toRows)
private def box20987_7_gram9_left : Option (Grid 12) := box20987_7_gram9_leftRows.map Grid.ofRows
private theorem box20987_7_gram9_left_eq : splitChild? row20987Orientation.signs box20987_7_gram5_right 0 0 0 7 (105129561647180) false = box20987_7_gram9_left := by decide +kernel

private def box20987_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram5_right 0 0 0 7 (105129561647180) true).map Grid.toRows)
private def box20987_7_gram9_right : Option (Grid 12) := box20987_7_gram9_rightRows.map Grid.ofRows
private theorem box20987_7_gram9_right_eq : splitChild? row20987Orientation.signs box20987_7_gram5_right 0 0 0 7 (105129561647180) true = box20987_7_gram9_right := by decide +kernel

private def box20987_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b893759871b37093b797b591b5b57473547154705487b3534150415470b5407540b340b13054109175507454717541b470b370734071407130))).map Grid.toRows)
private def box20987_7_gram10_run0 : Option (Grid 12) := box20987_7_gram10_run0Rows.map Grid.ofRows
private theorem box20987_7_gram10_run0_eq : (box20987_7_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b893759871b37093b797b591b5b57473547154705487b3534150415470b5407540b340b13054109175507454717541b470b370734071407130)) = box20987_7_gram10_run0 := by decide +kernel

private theorem box20987_7_gram10_run : box20987_7_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b893759871b37093b797b591b5b57473547154705487b3534150415470b5407540b340b13054109175507454717541b470b370734071407130) = box20987_7_gram10_run0 :=
  box20987_7_gram10_run0_eq

def box20987_7_gram10 : Tree 12 := .close 30 0x53b993b893759871b37093b797b591b5b57473547154705487b3534150415470b5407540b340b13054109175507454717541b470b370734071407130
private theorem box20987_7_gram10_checked : box20987_7_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram10_run (by decide +kernel)

private def box20987_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram9_right.bind (run row20987Orientation.signs 13 0x7364607276406340714021306072703232b0b370b27076407032))).map Grid.toRows)
private def box20987_7_gram11_run0 : Option (Grid 12) := box20987_7_gram11_run0Rows.map Grid.ofRows
private theorem box20987_7_gram11_run0_eq : (box20987_7_gram9_right.bind (run row20987Orientation.signs 13 0x7364607276406340714021306072703232b0b370b27076407032)) = box20987_7_gram11_run0 := by decide +kernel

private theorem box20987_7_gram11_run : box20987_7_gram9_right.bind (run row20987Orientation.signs 13 0x7364607276406340714021306072703232b0b370b27076407032) = box20987_7_gram11_run0 :=
  box20987_7_gram11_run0_eq

private def box20987_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram11_run0 0 0 0 11 (43902252845598) false).map Grid.toRows)
private def box20987_7_gram11_left : Option (Grid 12) := box20987_7_gram11_leftRows.map Grid.ofRows
private theorem box20987_7_gram11_left_eq : splitChild? row20987Orientation.signs box20987_7_gram11_run0 0 0 0 11 (43902252845598) false = box20987_7_gram11_left := by decide +kernel

private def box20987_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram11_run0 0 0 0 11 (43902252845598) true).map Grid.toRows)
private def box20987_7_gram11_right : Option (Grid 12) := box20987_7_gram11_rightRows.map Grid.ofRows
private theorem box20987_7_gram11_right_eq : splitChild? row20987Orientation.signs box20987_7_gram11_run0 0 0 0 11 (43902252845598) true = box20987_7_gram11_right := by decide +kernel

private def box20987_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram11_left.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b53275327132703297b1502187b032b0b470b370b27076407140b130213091b59175736487b380b3b573217380738463b53275327132703232b0b370b2707640b430b130))).map Grid.toRows)
private def box20987_7_gram12_run0 : Option (Grid 12) := box20987_7_gram12_run0Rows.map Grid.ofRows
private theorem box20987_7_gram12_run0_eq : (box20987_7_gram11_left.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b53275327132703297b1502187b032b0b470b370b27076407140b130213091b59175736487b380b3b573217380738463b53275327132703232b0b370b2707640b430b130)) = box20987_7_gram12_run0 := by decide +kernel

private def box20987_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram12_run0.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b5327532))).map Grid.toRows)
private def box20987_7_gram12_run32 : Option (Grid 12) := box20987_7_gram12_run32Rows.map Grid.ofRows
private theorem box20987_7_gram12_run32_eq : (box20987_7_gram12_run0.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b5327532)) = box20987_7_gram12_run32 := by decide +kernel

private def box20987_7_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram12_run32.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b640))).map Grid.toRows)
private def box20987_7_gram12_run64 : Option (Grid 12) := box20987_7_gram12_run64Rows.map Grid.ofRows
private theorem box20987_7_gram12_run64_eq : (box20987_7_gram12_run32.bind (run row20987Orientation.signs 32 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b640)) = box20987_7_gram12_run64 := by decide +kernel

private def box20987_7_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram12_run64.bind (run row20987Orientation.signs 6 0x60b996a89875907597b387b3))).map Grid.toRows)
private def box20987_7_gram12_run96 : Option (Grid 12) := box20987_7_gram12_run96Rows.map Grid.ofRows
private theorem box20987_7_gram12_run96_eq : (box20987_7_gram12_run64.bind (run row20987Orientation.signs 6 0x60b996a89875907597b387b3)) = box20987_7_gram12_run96 := by decide +kernel

private theorem box20987_7_gram12_run : box20987_7_gram11_left.bind (run row20987Orientation.signs 102 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b53275327132703297b1502187b032b0b470b370b27076407140b130213091b59175736487b380b3b573217380738463b53275327132703232b0b370b2707640b430b130) = box20987_7_gram12_run96 :=
  run_from_eq row20987Orientation.signs 32 70 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b53275327132703297b1502187b032b0b470b370b27076407140b130213091b59175736487b380b3b573217380738463b53275327132703232b0b370b2707640b430b130 box20987_7_gram12_run0_eq (run_from_eq row20987Orientation.signs 32 38 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b5327532 box20987_7_gram12_run32_eq (run_from_eq row20987Orientation.signs 32 6 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b640 box20987_7_gram12_run64_eq (box20987_7_gram12_run96_eq)))

def box20987_7_gram12 : Tree 12 := .close 102 0x60b996a89875907597b387b3975387538532753282515031b640864085b953b986a993b8b5979875937593b4736487b380b3857321738073875384536072b5327532987197b096b094b0b64076406340541085b990b77364905487b3b573607297b194b198719051502182b0b370764063407140b1302130541094b791b591757364217380736072b53275327132703297b1502187b032b0b470b370b27076407140b130213091b59175736487b380b3b573217380738463b53275327132703232b0b370b2707640b430b130
private theorem box20987_7_gram12_checked : box20987_7_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram12_run (by decide +kernel)

private def box20987_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram11_right.bind (run row20987Orientation.signs 30 0x91b587b3b57397b1905191b5947591757364b5736072b5327532b270764063407140b130736460727132703232b0b370b27076402130703232b0b270))).map Grid.toRows)
private def box20987_7_gram13_run0 : Option (Grid 12) := box20987_7_gram13_run0Rows.map Grid.ofRows
private theorem box20987_7_gram13_run0_eq : (box20987_7_gram11_right.bind (run row20987Orientation.signs 30 0x91b587b3b57397b1905191b5947591757364b5736072b5327532b270764063407140b130736460727132703232b0b370b27076402130703232b0b270)) = box20987_7_gram13_run0 := by decide +kernel

private theorem box20987_7_gram13_run : box20987_7_gram11_right.bind (run row20987Orientation.signs 30 0x91b587b3b57397b1905191b5947591757364b5736072b5327532b270764063407140b130736460727132703232b0b370b27076402130703232b0b270) = box20987_7_gram13_run0 :=
  box20987_7_gram13_run0_eq

private def box20987_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram13_run0 0 0 0 7 (117024271912341) false).map Grid.toRows)
private def box20987_7_gram13_left : Option (Grid 12) := box20987_7_gram13_leftRows.map Grid.ofRows
private theorem box20987_7_gram13_left_eq : splitChild? row20987Orientation.signs box20987_7_gram13_run0 0 0 0 7 (117024271912341) false = box20987_7_gram13_left := by decide +kernel

private def box20987_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram13_run0 0 0 0 7 (117024271912341) true).map Grid.toRows)
private def box20987_7_gram13_right : Option (Grid 12) := box20987_7_gram13_rightRows.map Grid.ofRows
private theorem box20987_7_gram13_right_eq : splitChild? row20987Orientation.signs box20987_7_gram13_run0 0 0 0 7 (117024271912341) true = box20987_7_gram13_right := by decide +kernel

private def box20987_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram13_left.bind (run row20987Orientation.signs 32 0xb395b3757364b5936372b53275329371537197b07640b34093b890b791b59175907593b473649054b573b27350736072b532753297b194b198715471537132b0b470b370b270764073407140))).map Grid.toRows)
private def box20987_7_gram14_run0 : Option (Grid 12) := box20987_7_gram14_run0Rows.map Grid.ofRows
private theorem box20987_7_gram14_run0_eq : (box20987_7_gram13_left.bind (run row20987Orientation.signs 32 0xb395b3757364b5936372b53275329371537197b07640b34093b890b791b59175907593b473649054b573b27350736072b532753297b194b198715471537132b0b470b370b270764073407140)) = box20987_7_gram14_run0 := by decide +kernel

private def box20987_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram14_run0.bind (run row20987Orientation.signs 6 0xb395b3757364b5936372b532))).map Grid.toRows)
private def box20987_7_gram14_run32 : Option (Grid 12) := box20987_7_gram14_run32Rows.map Grid.ofRows
private theorem box20987_7_gram14_run32_eq : (box20987_7_gram14_run0.bind (run row20987Orientation.signs 6 0xb395b3757364b5936372b532)) = box20987_7_gram14_run32 := by decide +kernel

private theorem box20987_7_gram14_run : box20987_7_gram13_left.bind (run row20987Orientation.signs 38 0xb395b3757364b5936372b53275329371537197b07640b34093b890b791b59175907593b473649054b573b27350736072b532753297b194b198715471537132b0b470b370b270764073407140) = box20987_7_gram14_run32 :=
  run_from_eq row20987Orientation.signs 32 6 0xb395b3757364b5936372b53275329371537197b07640b34093b890b791b59175907593b473649054b573b27350736072b532753297b194b198715471537132b0b470b370b270764073407140 box20987_7_gram14_run0_eq (box20987_7_gram14_run32_eq)

def box20987_7_gram14 : Tree 12 := .close 38 0xb395b3757364b5936372b53275329371537197b07640b34093b890b791b59175907593b473649054b573b27350736072b532753297b194b198715471537132b0b470b370b270764073407140
private theorem box20987_7_gram14_checked : box20987_7_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram14_run (by decide +kernel)

private def box20987_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram13_right.bind (run row20987Orientation.signs 22 0x90b7907597b390b397537532937153719341714093b894b791b59475b5327532703232b0b470b370b2707320))).map Grid.toRows)
private def box20987_7_gram15_run0 : Option (Grid 12) := box20987_7_gram15_run0Rows.map Grid.ofRows
private theorem box20987_7_gram15_run0_eq : (box20987_7_gram13_right.bind (run row20987Orientation.signs 22 0x90b7907597b390b397537532937153719341714093b894b791b59475b5327532703232b0b470b370b2707320)) = box20987_7_gram15_run0 := by decide +kernel

private theorem box20987_7_gram15_run : box20987_7_gram13_right.bind (run row20987Orientation.signs 22 0x90b7907597b390b397537532937153719341714093b894b791b59475b5327532703232b0b470b370b2707320) = box20987_7_gram15_run0 :=
  box20987_7_gram15_run0_eq

def box20987_7_gram15 : Tree 12 := .close 22 0x90b7907597b390b397537532937153719341714093b894b791b59475b5327532703232b0b470b370b2707320
private theorem box20987_7_gram15_checked : box20987_7_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram15_run (by decide +kernel)

def box20987_7_gram13 : Tree 12 := .split 30 0x91b587b3b57397b1905191b5947591757364b5736072b5327532b270764063407140b130736460727132703232b0b370b27076402130703232b0b270 0 7 (117024271912341) box20987_7_gram14 box20987_7_gram15
private theorem box20987_7_gram13_checked : box20987_7_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram13_run box20987_7_gram13_left_eq box20987_7_gram13_right_eq box20987_7_gram14_checked box20987_7_gram15_checked

def box20987_7_gram11 : Tree 12 := .split 13 0x7364607276406340714021306072703232b0b370b27076407032 0 11 (43902252845598) box20987_7_gram12 box20987_7_gram13
private theorem box20987_7_gram11_checked : box20987_7_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram11_run box20987_7_gram11_left_eq box20987_7_gram11_right_eq box20987_7_gram12_checked box20987_7_gram13_checked

def box20987_7_gram9 : Tree 12 := .split 0 0x0 0 7 (105129561647180) box20987_7_gram10 box20987_7_gram11
private theorem box20987_7_gram9_checked : box20987_7_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram9_run box20987_7_gram9_left_eq box20987_7_gram9_right_eq box20987_7_gram10_checked box20987_7_gram11_checked

def box20987_7_gram5 : Tree 12 := .split 3 0xb57373647640 0 11 (25808807743087) box20987_7_gram6 box20987_7_gram9
private theorem box20987_7_gram5_checked : box20987_7_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram5_run box20987_7_gram5_left_eq box20987_7_gram5_right_eq box20987_7_gram6_checked box20987_7_gram9_checked

def box20987_7_gram3 : Tree 12 := .split 1 0xb340 0 7 (78598446219457) box20987_7_gram4 box20987_7_gram5
private theorem box20987_7_gram3_checked : box20987_7_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram3_run box20987_7_gram3_left_eq box20987_7_gram3_right_eq box20987_7_gram4_checked box20987_7_gram5_checked

def box20987_7_gram1 : Tree 12 := .split 14 0x5410502121303210b073215321303210215321303210215321303210 0 11 (-10378082461936) box20987_7_gram2 box20987_7_gram3
theorem box20987_7_gram1_checked : box20987_7_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram1_run box20987_7_gram1_left_eq box20987_7_gram1_right_eq box20987_7_gram2_checked box20987_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
