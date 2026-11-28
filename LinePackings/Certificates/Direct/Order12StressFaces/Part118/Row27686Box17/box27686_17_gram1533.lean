module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1523_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_17_gram1533_run0 : Option (Grid 12) := box27686_17_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1533_run0_eq : (box27686_17_gram1523_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_17_gram1533_run0 := by decide +kernel

private theorem box27686_17_gram1533_run : box27686_17_gram1523_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_17_gram1533_run0 :=
  box27686_17_gram1533_run0_eq

private def box27686_17_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1533_run0 0 0 3 7 (123650446248919) false).map Grid.toRows)
private def box27686_17_gram1533_left : Option (Grid 12) := box27686_17_gram1533_leftRows.map Grid.ofRows
private theorem box27686_17_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1533_run0 0 0 3 7 (123650446248919) false = box27686_17_gram1533_left := by decide +kernel

private def box27686_17_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1533_run0 0 0 3 7 (123650446248919) true).map Grid.toRows)
private def box27686_17_gram1533_right : Option (Grid 12) := box27686_17_gram1533_rightRows.map Grid.ofRows
private theorem box27686_17_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1533_run0 0 0 3 7 (123650446248919) true = box27686_17_gram1533_right := by decide +kernel

private def box27686_17_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1533_left.bind (run row27686Orientation.signs 12 0x8571983092302130807387a1327032a787a3a273a3717031))).map Grid.toRows)
private def box27686_17_gram1534_run0 : Option (Grid 12) := box27686_17_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1534_run0_eq : (box27686_17_gram1533_left.bind (run row27686Orientation.signs 12 0x8571983092302130807387a1327032a787a3a273a3717031)) = box27686_17_gram1534_run0 := by decide +kernel

private theorem box27686_17_gram1534_run : box27686_17_gram1533_left.bind (run row27686Orientation.signs 12 0x8571983092302130807387a1327032a787a3a273a3717031) = box27686_17_gram1534_run0 :=
  box27686_17_gram1534_run0_eq

private def box27686_17_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1534_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram1534_left : Option (Grid 12) := box27686_17_gram1534_leftRows.map Grid.ofRows
private theorem box27686_17_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1534_run0 0 0 1 10 (103422215487222) false = box27686_17_gram1534_left := by decide +kernel

private def box27686_17_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1534_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram1534_right : Option (Grid 12) := box27686_17_gram1534_rightRows.map Grid.ofRows
private theorem box27686_17_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1534_run0 0 0 1 10 (103422215487222) true = box27686_17_gram1534_right := by decide +kernel

private def box27686_17_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1534_left.bind (run row27686Orientation.signs 5 0x4051507375a154a1a471))).map Grid.toRows)
private def box27686_17_gram1535_run0 : Option (Grid 12) := box27686_17_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1535_run0_eq : (box27686_17_gram1534_left.bind (run row27686Orientation.signs 5 0x4051507375a154a1a471)) = box27686_17_gram1535_run0 := by decide +kernel

private theorem box27686_17_gram1535_run : box27686_17_gram1534_left.bind (run row27686Orientation.signs 5 0x4051507375a154a1a471) = box27686_17_gram1535_run0 :=
  box27686_17_gram1535_run0_eq

private def box27686_17_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1535_run0 0 0 1 7 (-30504766946632) false).map Grid.toRows)
private def box27686_17_gram1535_left : Option (Grid 12) := box27686_17_gram1535_leftRows.map Grid.ofRows
private theorem box27686_17_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1535_run0 0 0 1 7 (-30504766946632) false = box27686_17_gram1535_left := by decide +kernel

private def box27686_17_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1535_run0 0 0 1 7 (-30504766946632) true).map Grid.toRows)
private def box27686_17_gram1535_right : Option (Grid 12) := box27686_17_gram1535_rightRows.map Grid.ofRows
private theorem box27686_17_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1535_run0 0 0 1 7 (-30504766946632) true = box27686_17_gram1535_right := by decide +kernel

private def box27686_17_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1535_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b39897838173984391439043547153714371a27140519731503184a08490327098302130632084a743a732a7a07380736472a072607287a175a142a1a4715471a3716371537187317031))).map Grid.toRows)
private def box27686_17_gram1536_run0 : Option (Grid 12) := box27686_17_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1536_run0_eq : (box27686_17_gram1535_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b39897838173984391439043547153714371a27140519731503184a08490327098302130632084a743a732a7a07380736472a072607287a175a142a1a4715471a3716371537187317031)) = box27686_17_gram1536_run0 := by decide +kernel

private def box27686_17_gram1536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1536_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b3989783817398439143))).map Grid.toRows)
private def box27686_17_gram1536_run32 : Option (Grid 12) := box27686_17_gram1536_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1536_run32_eq : (box27686_17_gram1536_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b3989783817398439143)) = box27686_17_gram1536_run32 := by decide +kernel

private def box27686_17_gram1536_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1536_run32.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b740))).map Grid.toRows)
private def box27686_17_gram1536_run64 : Option (Grid 12) := box27686_17_gram1536_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1536_run64_eq : (box27686_17_gram1536_run32.bind (run row27686Orientation.signs 32 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b740)) = box27686_17_gram1536_run64 := by decide +kernel

private def box27686_17_gram1536_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1536_run64.bind (run row27686Orientation.signs 11 0xb094b453b562b062b3526052b281b19782b652b6b175))).map Grid.toRows)
private def box27686_17_gram1536_run96 : Option (Grid 12) := box27686_17_gram1536_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1536_run96_eq : (box27686_17_gram1536_run64.bind (run row27686Orientation.signs 11 0xb094b453b562b062b3526052b281b19782b652b6b175)) = box27686_17_gram1536_run96 := by decide +kernel

private theorem box27686_17_gram1536_run : box27686_17_gram1535_left.bind (run row27686Orientation.signs 107 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b39897838173984391439043547153714371a27140519731503184a08490327098302130632084a743a732a7a07380736472a072607287a175a142a1a4715471a3716371537187317031) = box27686_17_gram1536_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b39897838173984391439043547153714371a27140519731503184a08490327098302130632084a743a732a7a07380736472a072607287a175a142a1a4715471a3716371537187317031 box27686_17_gram1536_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b3989783817398439143 box27686_17_gram1536_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b740 box27686_17_gram1536_run64_eq (box27686_17_gram1536_run96_eq)))

def box27686_17_gram1536 : Tree 12 := .close 107 0xb094b453b562b062b3526052b281b19782b652b6b175b265b792b562b781b281b597b19752b6b781b281b1a086b996b8b398b098b597b297b19797838073b792967287a1b7819571827192a0a980b180a9409840b7408640b098b197b084b7839783b08381738073975364539043b792769287a1a27152719541403184a092a082a08490a980a94098402130b39897838173984391439043547153714371a27140519731503184a08490327098302130632084a743a732a7a07380736472a072607287a175a142a1a4715471a3716371537187317031
private theorem box27686_17_gram1536_checked : box27686_17_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1535_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1536_run (by decide +kernel)

private def box27686_17_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1535_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967586756175867195718571a27176212130321021a7769296726152a271527197419731923192a0a94098302130321032a721a7a983a07380739143a07287a175a1a3714371a2717031))).map Grid.toRows)
private def box27686_17_gram1537_run0 : Option (Grid 12) := box27686_17_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1537_run0_eq : (box27686_17_gram1535_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967586756175867195718571a27176212130321021a7769296726152a271527197419731923192a0a94098302130321032a721a7a983a07380739143a07287a175a1a3714371a2717031)) = box27686_17_gram1537_run0 := by decide +kernel

private def box27686_17_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1537_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b896758675617586719571))).map Grid.toRows)
private def box27686_17_gram1537_run32 : Option (Grid 12) := box27686_17_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1537_run32_eq : (box27686_17_gram1537_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b896758675617586719571)) = box27686_17_gram1537_run32 := by decide +kernel

private theorem box27686_17_gram1537_run : box27686_17_gram1535_right.bind (run row27686Orientation.signs 41 0x826182a086b996b8967586756175867195718571a27176212130321021a7769296726152a271527197419731923192a0a94098302130321032a721a7a983a07380739143a07287a175a1a3714371a2717031) = box27686_17_gram1537_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826182a086b996b8967586756175867195718571a27176212130321021a7769296726152a271527197419731923192a0a94098302130321032a721a7a983a07380739143a07287a175a1a3714371a2717031 box27686_17_gram1537_run0_eq (box27686_17_gram1537_run32_eq)

def box27686_17_gram1537 : Tree 12 := .close 41 0x826182a086b996b8967586756175867195718571a27176212130321021a7769296726152a271527197419731923192a0a94098302130321032a721a7a983a07380739143a07287a175a1a3714371a2717031
private theorem box27686_17_gram1537_checked : box27686_17_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1535_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1537_run (by decide +kernel)

def box27686_17_gram1535 : Tree 12 := .split 5 0x4051507375a154a1a471 1 7 (-30504766946632) box27686_17_gram1536 box27686_17_gram1537
private theorem box27686_17_gram1535_checked : box27686_17_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1534_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1535_run box27686_17_gram1535_left_eq box27686_17_gram1535_right_eq box27686_17_gram1536_checked box27686_17_gram1537_checked

private def box27686_17_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1534_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a32184a084902130321021a7914376a2615252a1a2715271a05140512130321021a75371a27184a09830213032a79783a0738073507387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram1538_run0 : Option (Grid 12) := box27686_17_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1538_run0_eq : (box27686_17_gram1534_right.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a32184a084902130321021a7914376a2615252a1a2715271a05140512130321021a75371a27184a09830213032a79783a0738073507387a185a175a154a1a471a371)) = box27686_17_gram1538_run0 := by decide +kernel

private def box27686_17_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1538_run0.bind (run row27686Orientation.signs 24 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a321))).map Grid.toRows)
private def box27686_17_gram1538_run32 : Option (Grid 12) := box27686_17_gram1538_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1538_run32_eq : (box27686_17_gram1538_run0.bind (run row27686Orientation.signs 24 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a321)) = box27686_17_gram1538_run32 := by decide +kernel

private theorem box27686_17_gram1538_run : box27686_17_gram1534_right.bind (run row27686Orientation.signs 56 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a32184a084902130321021a7914376a2615252a1a2715271a05140512130321021a75371a27184a09830213032a79783a0738073507387a185a175a154a1a471a371) = box27686_17_gram1538_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a32184a084902130321021a7914376a2615252a1a2715271a05140512130321021a75371a27184a09830213032a79783a0738073507387a185a175a154a1a471a371 box27686_17_gram1538_run0_eq (box27686_17_gram1538_run32_eq)

def box27686_17_gram1538 : Tree 12 := .close 56 0xa382a372a27182612130321086b996b832a721a796758675617587a382739753a37286719571a271954185417621a32184a084902130321021a7914376a2615252a1a2715271a05140512130321021a75371a27184a09830213032a79783a0738073507387a185a175a154a1a471a371
private theorem box27686_17_gram1538_checked : box27686_17_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1534_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1538_run (by decide +kernel)

def box27686_17_gram1534 : Tree 12 := .split 12 0x8571983092302130807387a1327032a787a3a273a3717031 1 10 (103422215487222) box27686_17_gram1535 box27686_17_gram1538
private theorem box27686_17_gram1534_checked : box27686_17_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1533_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1534_run box27686_17_gram1534_left_eq box27686_17_gram1534_right_eq box27686_17_gram1535_checked box27686_17_gram1538_checked

private def box27686_17_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1533_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210213032a792735073a37187317031))).map Grid.toRows)
private def box27686_17_gram1539_run0 : Option (Grid 12) := box27686_17_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1539_run0_eq : (box27686_17_gram1533_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210213032a792735073a37187317031)) = box27686_17_gram1539_run0 := by decide +kernel

private theorem box27686_17_gram1539_run : box27686_17_gram1533_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210213032a792735073a37187317031) = box27686_17_gram1539_run0 :=
  box27686_17_gram1539_run0_eq

private def box27686_17_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1539_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram1539_left : Option (Grid 12) := box27686_17_gram1539_leftRows.map Grid.ofRows
private theorem box27686_17_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1539_run0 0 0 1 10 (103422215487222) false = box27686_17_gram1539_left := by decide +kernel

private def box27686_17_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1539_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram1539_right : Option (Grid 12) := box27686_17_gram1539_rightRows.map Grid.ofRows
private theorem box27686_17_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1539_run0 0 0 1 10 (103422215487222) true = box27686_17_gram1539_right := by decide +kernel

private def box27686_17_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1539_left.bind (run row27686Orientation.signs 32 0x9231403192a084904390a081a9714031602184a04390a9809783817380739143904387a1a0814031983043a78173a073807376a287a175a1a971a471a371a271))).map Grid.toRows)
private def box27686_17_gram1540_run0 : Option (Grid 12) := box27686_17_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1540_run0_eq : (box27686_17_gram1539_left.bind (run row27686Orientation.signs 32 0x9231403192a084904390a081a9714031602184a04390a9809783817380739143904387a1a0814031983043a78173a073807376a287a175a1a971a471a371a271)) = box27686_17_gram1540_run0 := by decide +kernel

private theorem box27686_17_gram1540_run : box27686_17_gram1539_left.bind (run row27686Orientation.signs 32 0x9231403192a084904390a081a9714031602184a04390a9809783817380739143904387a1a0814031983043a78173a073807376a287a175a1a971a471a371a271) = box27686_17_gram1540_run0 :=
  box27686_17_gram1540_run0_eq

private def box27686_17_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1540_run0 0 0 1 7 (-30504766946632) false).map Grid.toRows)
private def box27686_17_gram1540_left : Option (Grid 12) := box27686_17_gram1540_leftRows.map Grid.ofRows
private theorem box27686_17_gram1540_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1540_run0 0 0 1 7 (-30504766946632) false = box27686_17_gram1540_left := by decide +kernel

private def box27686_17_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1540_run0 0 0 1 7 (-30504766946632) true).map Grid.toRows)
private def box27686_17_gram1540_right : Option (Grid 12) := box27686_17_gram1540_rightRows.map Grid.ofRows
private theorem box27686_17_gram1540_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1540_run0 0 0 1 7 (-30504766946632) true = box27686_17_gram1540_right := by decide +kernel

private def box27686_17_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1540_left.bind (run row27686Orientation.signs 32 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a9803270984021306320321084a743a782a732a721a797838173a07380739143904376929672607287a175a1a4715471a371637153714371a2717051973187317031))).map Grid.toRows)
private def box27686_17_gram1541_run0 : Option (Grid 12) := box27686_17_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1541_run0_eq : (box27686_17_gram1540_left.bind (run row27686Orientation.signs 32 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a9803270984021306320321084a743a782a732a721a797838173a07380739143904376929672607287a175a1a4715471a371637153714371a2717051973187317031)) = box27686_17_gram1541_run0 := by decide +kernel

private def box27686_17_gram1541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1541_run0.bind (run row27686Orientation.signs 32 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a980))).map Grid.toRows)
private def box27686_17_gram1541_run32 : Option (Grid 12) := box27686_17_gram1541_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1541_run32_eq : (box27686_17_gram1541_run0.bind (run row27686Orientation.signs 32 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a980)) = box27686_17_gram1541_run32 := by decide +kernel

private def box27686_17_gram1541_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1541_run32.bind (run row27686Orientation.signs 5 0x856252a1867185718271))).map Grid.toRows)
private def box27686_17_gram1541_run64 : Option (Grid 12) := box27686_17_gram1541_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1541_run64_eq : (box27686_17_gram1541_run32.bind (run row27686Orientation.signs 5 0x856252a1867185718271)) = box27686_17_gram1541_run64 := by decide +kernel

private theorem box27686_17_gram1541_run : box27686_17_gram1540_left.bind (run row27686Orientation.signs 69 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a9803270984021306320321084a743a782a732a721a797838173a07380739143904376929672607287a175a1a4715471a371637153714371a2717051973187317031) = box27686_17_gram1541_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a9803270984021306320321084a743a782a732a721a797838173a07380739143904376929672607287a175a1a4715471a371637153714371a2717051973187317031 box27686_17_gram1541_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a980 box27686_17_gram1541_run32_eq (box27686_17_gram1541_run64_eq))

def box27686_17_gram1541 : Tree 12 := .close 69 0x856252a1867185718271527185417621849098402130321086b996b821a761758673817380739043769296726352615287a152a154715371a27152714051973154319231503192a0a9803270984021306320321084a743a782a732a721a797838173a07380739143904376929672607287a175a1a4715471a371637153714371a2717051973187317031
private theorem box27686_17_gram1541_checked : box27686_17_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1540_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1541_run (by decide +kernel)

private def box27686_17_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1540_right.bind (run row27686Orientation.signs 32 0xa09898b69675a9838673807387a26352a032703252a1a9719571a27182718721762198308230213063206120321032a721a7807391439043a072607275a1a37163714371a2719741973187317031))).map Grid.toRows)
private def box27686_17_gram1542_run0 : Option (Grid 12) := box27686_17_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1542_run0_eq : (box27686_17_gram1540_right.bind (run row27686Orientation.signs 32 0xa09898b69675a9838673807387a26352a032703252a1a9719571a27182718721762198308230213063206120321032a721a7807391439043a072607275a1a37163714371a2719741973187317031)) = box27686_17_gram1542_run0 := by decide +kernel

private def box27686_17_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1542_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a9838673807387a2))).map Grid.toRows)
private def box27686_17_gram1542_run32 : Option (Grid 12) := box27686_17_gram1542_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1542_run32_eq : (box27686_17_gram1542_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a9838673807387a2)) = box27686_17_gram1542_run32 := by decide +kernel

private theorem box27686_17_gram1542_run : box27686_17_gram1540_right.bind (run row27686Orientation.signs 39 0xa09898b69675a9838673807387a26352a032703252a1a9719571a27182718721762198308230213063206120321032a721a7807391439043a072607275a1a37163714371a2719741973187317031) = box27686_17_gram1542_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa09898b69675a9838673807387a26352a032703252a1a9719571a27182718721762198308230213063206120321032a721a7807391439043a072607275a1a37163714371a2719741973187317031 box27686_17_gram1542_run0_eq (box27686_17_gram1542_run32_eq)

def box27686_17_gram1542 : Tree 12 := .close 39 0xa09898b69675a9838673807387a26352a032703252a1a9719571a27182718721762198308230213063206120321032a721a7807391439043a072607275a1a37163714371a2719741973187317031
private theorem box27686_17_gram1542_checked : box27686_17_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1540_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1542_run (by decide +kernel)

def box27686_17_gram1540 : Tree 12 := .split 32 0x9231403192a084904390a081a9714031602184a04390a9809783817380739143904387a1a0814031983043a78173a073807376a287a175a1a971a471a371a271 1 7 (-30504766946632) box27686_17_gram1541 box27686_17_gram1542
private theorem box27686_17_gram1540_checked : box27686_17_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1539_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1540_run box27686_17_gram1540_left_eq box27686_17_gram1540_right_eq box27686_17_gram1541_checked box27686_17_gram1542_checked

private def box27686_17_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1539_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_17_gram1543_run0 : Option (Grid 12) := box27686_17_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1543_run0_eq : (box27686_17_gram1539_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_17_gram1543_run0 := by decide +kernel

private theorem box27686_17_gram1543_run : box27686_17_gram1539_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_17_gram1543_run0 :=
  box27686_17_gram1543_run0_eq

def box27686_17_gram1543 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_17_gram1543_checked : box27686_17_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1539_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1543_run (by decide +kernel)

def box27686_17_gram1539 : Tree 12 := .split 13 0x213032102130321021303210213032a792735073a37187317031 1 10 (103422215487222) box27686_17_gram1540 box27686_17_gram1543
private theorem box27686_17_gram1539_checked : box27686_17_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1533_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1539_run box27686_17_gram1539_left_eq box27686_17_gram1539_right_eq box27686_17_gram1540_checked box27686_17_gram1543_checked

def box27686_17_gram1533 : Tree 12 := .split 1 0x4371 3 7 (123650446248919) box27686_17_gram1534 box27686_17_gram1539
theorem box27686_17_gram1533_checked : box27686_17_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1523_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1533_run box27686_17_gram1533_left_eq box27686_17_gram1533_right_eq box27686_17_gram1534_checked box27686_17_gram1539_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
