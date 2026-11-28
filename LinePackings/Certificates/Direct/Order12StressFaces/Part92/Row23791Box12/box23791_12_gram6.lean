module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12.Bounds

/-! # Gram checks for row 23791 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram5_left.bind (run row23791Orientation.signs 6 0x321021606052502161204210))).map Grid.toRows)
private def box23791_12_gram6_run0 : Option (Grid 12) := box23791_12_gram6_run0Rows.map Grid.ofRows
private theorem box23791_12_gram6_run0_eq : (box23791_12_gram5_left.bind (run row23791Orientation.signs 6 0x321021606052502161204210)) = box23791_12_gram6_run0 := by decide +kernel

private theorem box23791_12_gram6_run : box23791_12_gram5_left.bind (run row23791Orientation.signs 6 0x321021606052502161204210) = box23791_12_gram6_run0 :=
  box23791_12_gram6_run0_eq

private def box23791_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram6_run0 0 0 0 7 (104248012546958) false).map Grid.toRows)
private def box23791_12_gram6_left : Option (Grid 12) := box23791_12_gram6_leftRows.map Grid.ofRows
private theorem box23791_12_gram6_left_eq : splitChild? row23791Orientation.signs box23791_12_gram6_run0 0 0 0 7 (104248012546958) false = box23791_12_gram6_left := by decide +kernel

private def box23791_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram6_run0 0 0 0 7 (104248012546958) true).map Grid.toRows)
private def box23791_12_gram6_right : Option (Grid 12) := box23791_12_gram6_rightRows.map Grid.ofRows
private theorem box23791_12_gram6_right_eq : splitChild? row23791Orientation.signs box23791_12_gram6_run0 0 0 0 7 (104248012546958) true = box23791_12_gram6_right := by decide +kernel

private def box23791_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram6_left.bind (run row23791Orientation.signs 2 0x81328261))).map Grid.toRows)
private def box23791_12_gram7_run0 : Option (Grid 12) := box23791_12_gram7_run0Rows.map Grid.ofRows
private theorem box23791_12_gram7_run0_eq : (box23791_12_gram6_left.bind (run row23791Orientation.signs 2 0x81328261)) = box23791_12_gram7_run0 := by decide +kernel

private theorem box23791_12_gram7_run : box23791_12_gram6_left.bind (run row23791Orientation.signs 2 0x81328261) = box23791_12_gram7_run0 :=
  box23791_12_gram7_run0_eq

private def box23791_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram7_run0 0 0 1 2 (74040922521740) false).map Grid.toRows)
private def box23791_12_gram7_left : Option (Grid 12) := box23791_12_gram7_leftRows.map Grid.ofRows
private theorem box23791_12_gram7_left_eq : splitChild? row23791Orientation.signs box23791_12_gram7_run0 0 0 1 2 (74040922521740) false = box23791_12_gram7_left := by decide +kernel

private def box23791_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram7_run0 0 0 1 2 (74040922521740) true).map Grid.toRows)
private def box23791_12_gram7_right : Option (Grid 12) := box23791_12_gram7_rightRows.map Grid.ofRows
private theorem box23791_12_gram7_right_eq : splitChild? row23791Orientation.signs box23791_12_gram7_run0 0 0 1 2 (74040922521740) true = box23791_12_gram7_right := by decide +kernel

private def box23791_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram7_left.bind (run row23791Orientation.signs 32 0xa096a0769083a692a072a6718061762171a9a29791868193928398639762916271629231216076206310918692839863635260528132826132515321502171206120))).map Grid.toRows)
private def box23791_12_gram8_run0 : Option (Grid 12) := box23791_12_gram8_run0Rows.map Grid.ofRows
private theorem box23791_12_gram8_run0_eq : (box23791_12_gram7_left.bind (run row23791Orientation.signs 32 0xa096a0769083a692a072a6718061762171a9a29791868193928398639762916271629231216076206310918692839863635260528132826132515321502171206120)) = box23791_12_gram8_run0 := by decide +kernel

private def box23791_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram8_run0.bind (run row23791Orientation.signs 1 0xa096))).map Grid.toRows)
private def box23791_12_gram8_run32 : Option (Grid 12) := box23791_12_gram8_run32Rows.map Grid.ofRows
private theorem box23791_12_gram8_run32_eq : (box23791_12_gram8_run0.bind (run row23791Orientation.signs 1 0xa096)) = box23791_12_gram8_run32 := by decide +kernel

private theorem box23791_12_gram8_run : box23791_12_gram7_left.bind (run row23791Orientation.signs 33 0xa096a0769083a692a072a6718061762171a9a29791868193928398639762916271629231216076206310918692839863635260528132826132515321502171206120) = box23791_12_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 1 0xa096a0769083a692a072a6718061762171a9a29791868193928398639762916271629231216076206310918692839863635260528132826132515321502171206120 box23791_12_gram8_run0_eq (box23791_12_gram8_run32_eq)

def box23791_12_gram8 : Tree 12 := .close 33 0xa096a0769083a692a072a6718061762171a9a29791868193928398639762916271629231216076206310918692839863635260528132826132515321502171206120
private theorem box23791_12_gram8_checked : box23791_12_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram8_run (by decide +kernel)

private def box23791_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram7_right.bind (run row23791Orientation.signs 32 0x92319162923191627532813282619231842191869283738271829162813280328261813243818261923191869283986381328261632163526152605281325321502173203210))).map Grid.toRows)
private def box23791_12_gram9_run0 : Option (Grid 12) := box23791_12_gram9_run0Rows.map Grid.ofRows
private theorem box23791_12_gram9_run0_eq : (box23791_12_gram7_right.bind (run row23791Orientation.signs 32 0x92319162923191627532813282619231842191869283738271829162813280328261813243818261923191869283986381328261632163526152605281325321502173203210)) = box23791_12_gram9_run0 := by decide +kernel

private def box23791_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram9_run0.bind (run row23791Orientation.signs 3 0x923191629231))).map Grid.toRows)
private def box23791_12_gram9_run32 : Option (Grid 12) := box23791_12_gram9_run32Rows.map Grid.ofRows
private theorem box23791_12_gram9_run32_eq : (box23791_12_gram9_run0.bind (run row23791Orientation.signs 3 0x923191629231)) = box23791_12_gram9_run32 := by decide +kernel

private theorem box23791_12_gram9_run : box23791_12_gram7_right.bind (run row23791Orientation.signs 35 0x92319162923191627532813282619231842191869283738271829162813280328261813243818261923191869283986381328261632163526152605281325321502173203210) = box23791_12_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x92319162923191627532813282619231842191869283738271829162813280328261813243818261923191869283986381328261632163526152605281325321502173203210 box23791_12_gram9_run0_eq (box23791_12_gram9_run32_eq)

private def box23791_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram9_run32 0 0 0 7 (93813768312556) false).map Grid.toRows)
private def box23791_12_gram9_left : Option (Grid 12) := box23791_12_gram9_leftRows.map Grid.ofRows
private theorem box23791_12_gram9_left_eq : splitChild? row23791Orientation.signs box23791_12_gram9_run32 0 0 0 7 (93813768312556) false = box23791_12_gram9_left := by decide +kernel

private def box23791_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram9_run32 0 0 0 7 (93813768312556) true).map Grid.toRows)
private def box23791_12_gram9_right : Option (Grid 12) := box23791_12_gram9_rightRows.map Grid.ofRows
private theorem box23791_12_gram9_right_eq : splitChild? row23791Orientation.signs box23791_12_gram9_run32 0 0 0 7 (93813768312556) true = box23791_12_gram9_right := by decide +kernel

private def box23791_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram9_left.bind (run row23791Orientation.signs 32 0xa753a372a5327532a391a541a241732153212170731071a991a7a17671a44273a18274324251a841543184214321a8b7a697a2974273745397627562768142814371876174514351748054708720762073207120))).map Grid.toRows)
private def box23791_12_gram10_run0 : Option (Grid 12) := box23791_12_gram10_run0Rows.map Grid.ofRows
private theorem box23791_12_gram10_run0_eq : (box23791_12_gram9_left.bind (run row23791Orientation.signs 32 0xa753a372a5327532a391a541a241732153212170731071a991a7a17671a44273a18274324251a841543184214321a8b7a697a2974273745397627562768142814371876174514351748054708720762073207120)) = box23791_12_gram10_run0 := by decide +kernel

private def box23791_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram10_run0.bind (run row23791Orientation.signs 10 0xa753a372a5327532a391a541a241732153212170))).map Grid.toRows)
private def box23791_12_gram10_run32 : Option (Grid 12) := box23791_12_gram10_run32Rows.map Grid.ofRows
private theorem box23791_12_gram10_run32_eq : (box23791_12_gram10_run0.bind (run row23791Orientation.signs 10 0xa753a372a5327532a391a541a241732153212170)) = box23791_12_gram10_run32 := by decide +kernel

private theorem box23791_12_gram10_run : box23791_12_gram9_left.bind (run row23791Orientation.signs 42 0xa753a372a5327532a391a541a241732153212170731071a991a7a17671a44273a18274324251a841543184214321a8b7a697a2974273745397627562768142814371876174514351748054708720762073207120) = box23791_12_gram10_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0xa753a372a5327532a391a541a241732153212170731071a991a7a17671a44273a18274324251a841543184214321a8b7a697a2974273745397627562768142814371876174514351748054708720762073207120 box23791_12_gram10_run0_eq (box23791_12_gram10_run32_eq)

def box23791_12_gram10 : Tree 12 := .close 42 0xa753a372a5327532a391a541a241732153212170731071a991a7a17671a44273a18274324251a841543184214321a8b7a697a2974273745397627562768142814371876174514351748054708720762073207120
private theorem box23791_12_gram10_checked : box23791_12_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram10_run (by decide +kernel)

private def box23791_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram9_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_12_gram11_run0 : Option (Grid 12) := box23791_12_gram11_run0Rows.map Grid.ofRows
private theorem box23791_12_gram11_run0_eq : (box23791_12_gram9_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_12_gram11_run0 := by decide +kernel

private theorem box23791_12_gram11_run : box23791_12_gram9_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_12_gram11_run0 :=
  box23791_12_gram11_run0_eq

private def box23791_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram11_run0 0 0 1 2 (80515125125508) false).map Grid.toRows)
private def box23791_12_gram11_left : Option (Grid 12) := box23791_12_gram11_leftRows.map Grid.ofRows
private theorem box23791_12_gram11_left_eq : splitChild? row23791Orientation.signs box23791_12_gram11_run0 0 0 1 2 (80515125125508) false = box23791_12_gram11_left := by decide +kernel

private def box23791_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram11_run0 0 0 1 2 (80515125125508) true).map Grid.toRows)
private def box23791_12_gram11_right : Option (Grid 12) := box23791_12_gram11_rightRows.map Grid.ofRows
private theorem box23791_12_gram11_right_eq : splitChild? row23791Orientation.signs box23791_12_gram11_run0 0 0 1 2 (80515125125508) true = box23791_12_gram11_right := by decide +kernel

private def box23791_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram11_left.bind (run row23791Orientation.signs 28 0x217071a991a7a1979186a1769863a6929762916281328261923163217620a297918692839863976291626352615260525321502171203210))).map Grid.toRows)
private def box23791_12_gram12_run0 : Option (Grid 12) := box23791_12_gram12_run0Rows.map Grid.ofRows
private theorem box23791_12_gram12_run0_eq : (box23791_12_gram11_left.bind (run row23791Orientation.signs 28 0x217071a991a7a1979186a1769863a6929762916281328261923163217620a297918692839863976291626352615260525321502171203210)) = box23791_12_gram12_run0 := by decide +kernel

private theorem box23791_12_gram12_run : box23791_12_gram11_left.bind (run row23791Orientation.signs 28 0x217071a991a7a1979186a1769863a6929762916281328261923163217620a297918692839863976291626352615260525321502171203210) = box23791_12_gram12_run0 :=
  box23791_12_gram12_run0_eq

def box23791_12_gram12 : Tree 12 := .close 28 0x217071a991a7a1979186a1769863a6929762916281328261923163217620a297918692839863976291626352615260525321502171203210
private theorem box23791_12_gram12_checked : box23791_12_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram12_run (by decide +kernel)

private def box23791_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram11_right.bind (run row23791Orientation.signs 24 0x217071a991a7a197a176a69271829762916292317620a297918692839863976291626352615260525321502171203210))).map Grid.toRows)
private def box23791_12_gram13_run0 : Option (Grid 12) := box23791_12_gram13_run0Rows.map Grid.ofRows
private theorem box23791_12_gram13_run0_eq : (box23791_12_gram11_right.bind (run row23791Orientation.signs 24 0x217071a991a7a197a176a69271829762916292317620a297918692839863976291626352615260525321502171203210)) = box23791_12_gram13_run0 := by decide +kernel

private theorem box23791_12_gram13_run : box23791_12_gram11_right.bind (run row23791Orientation.signs 24 0x217071a991a7a197a176a69271829762916292317620a297918692839863976291626352615260525321502171203210) = box23791_12_gram13_run0 :=
  box23791_12_gram13_run0_eq

def box23791_12_gram13 : Tree 12 := .close 24 0x217071a991a7a197a176a69271829762916292317620a297918692839863976291626352615260525321502171203210
private theorem box23791_12_gram13_checked : box23791_12_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram13_run (by decide +kernel)

def box23791_12_gram11 : Tree 12 := .split 1 0x7620 1 2 (80515125125508) box23791_12_gram12 box23791_12_gram13
private theorem box23791_12_gram11_checked : box23791_12_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram11_run box23791_12_gram11_left_eq box23791_12_gram11_right_eq box23791_12_gram12_checked box23791_12_gram13_checked

def box23791_12_gram9 : Tree 12 := .split 35 0x92319162923191627532813282619231842191869283738271829162813280328261813243818261923191869283986381328261632163526152605281325321502173203210 0 7 (93813768312556) box23791_12_gram10 box23791_12_gram11
private theorem box23791_12_gram9_checked : box23791_12_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram9_run box23791_12_gram9_left_eq box23791_12_gram9_right_eq box23791_12_gram10_checked box23791_12_gram11_checked

def box23791_12_gram7 : Tree 12 := .split 2 0x81328261 1 2 (74040922521740) box23791_12_gram8 box23791_12_gram9
private theorem box23791_12_gram7_checked : box23791_12_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram7_run box23791_12_gram7_left_eq box23791_12_gram7_right_eq box23791_12_gram8_checked box23791_12_gram9_checked

private def box23791_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram6_right.bind (run row23791Orientation.signs 2 0x81328261))).map Grid.toRows)
private def box23791_12_gram14_run0 : Option (Grid 12) := box23791_12_gram14_run0Rows.map Grid.ofRows
private theorem box23791_12_gram14_run0_eq : (box23791_12_gram6_right.bind (run row23791Orientation.signs 2 0x81328261)) = box23791_12_gram14_run0 := by decide +kernel

private theorem box23791_12_gram14_run : box23791_12_gram6_right.bind (run row23791Orientation.signs 2 0x81328261) = box23791_12_gram14_run0 :=
  box23791_12_gram14_run0_eq

private def box23791_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram14_run0 0 0 1 2 (74040922521740) false).map Grid.toRows)
private def box23791_12_gram14_left : Option (Grid 12) := box23791_12_gram14_leftRows.map Grid.ofRows
private theorem box23791_12_gram14_left_eq : splitChild? row23791Orientation.signs box23791_12_gram14_run0 0 0 1 2 (74040922521740) false = box23791_12_gram14_left := by decide +kernel

private def box23791_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram14_run0 0 0 1 2 (74040922521740) true).map Grid.toRows)
private def box23791_12_gram14_right : Option (Grid 12) := box23791_12_gram14_rightRows.map Grid.ofRows
private theorem box23791_12_gram14_right_eq : splitChild? row23791Orientation.signs box23791_12_gram14_run0 0 0 1 2 (74040922521740) true = box23791_12_gram14_right := by decide +kernel

private def box23791_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram14_left.bind (run row23791Orientation.signs 32 0x92a7a297a296a671976071607620a176a6926052923190315021716021607620a297918681939283986397629162605282619231502121607620631091869283986363526052813282613251532150216120))).map Grid.toRows)
private def box23791_12_gram15_run0 : Option (Grid 12) := box23791_12_gram15_run0Rows.map Grid.ofRows
private theorem box23791_12_gram15_run0_eq : (box23791_12_gram14_left.bind (run row23791Orientation.signs 32 0x92a7a297a296a671976071607620a176a6926052923190315021716021607620a297918681939283986397629162605282619231502121607620631091869283986363526052813282613251532150216120)) = box23791_12_gram15_run0 := by decide +kernel

private def box23791_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram15_run0.bind (run row23791Orientation.signs 9 0x92a7a297a296a671976071607620a176a692))).map Grid.toRows)
private def box23791_12_gram15_run32 : Option (Grid 12) := box23791_12_gram15_run32Rows.map Grid.ofRows
private theorem box23791_12_gram15_run32_eq : (box23791_12_gram15_run0.bind (run row23791Orientation.signs 9 0x92a7a297a296a671976071607620a176a692)) = box23791_12_gram15_run32 := by decide +kernel

private theorem box23791_12_gram15_run : box23791_12_gram14_left.bind (run row23791Orientation.signs 41 0x92a7a297a296a671976071607620a176a6926052923190315021716021607620a297918681939283986397629162605282619231502121607620631091869283986363526052813282613251532150216120) = box23791_12_gram15_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x92a7a297a296a671976071607620a176a6926052923190315021716021607620a297918681939283986397629162605282619231502121607620631091869283986363526052813282613251532150216120 box23791_12_gram15_run0_eq (box23791_12_gram15_run32_eq)

def box23791_12_gram15 : Tree 12 := .close 41 0x92a7a297a296a671976071607620a176a6926052923190315021716021607620a297918681939283986397629162605282619231502121607620631091869283986363526052813282613251532150216120
private theorem box23791_12_gram15_checked : box23791_12_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram15_run (by decide +kernel)

private def box23791_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram14_right.bind (run row23791Orientation.signs 17 0x92839162853281326481826192316421918698636352615260528132632150213210))).map Grid.toRows)
private def box23791_12_gram16_run0 : Option (Grid 12) := box23791_12_gram16_run0Rows.map Grid.ofRows
private theorem box23791_12_gram16_run0_eq : (box23791_12_gram14_right.bind (run row23791Orientation.signs 17 0x92839162853281326481826192316421918698636352615260528132632150213210)) = box23791_12_gram16_run0 := by decide +kernel

private theorem box23791_12_gram16_run : box23791_12_gram14_right.bind (run row23791Orientation.signs 17 0x92839162853281326481826192316421918698636352615260528132632150213210) = box23791_12_gram16_run0 :=
  box23791_12_gram16_run0_eq

private def box23791_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram16_run0 0 0 0 7 (114682256781360) false).map Grid.toRows)
private def box23791_12_gram16_left : Option (Grid 12) := box23791_12_gram16_leftRows.map Grid.ofRows
private theorem box23791_12_gram16_left_eq : splitChild? row23791Orientation.signs box23791_12_gram16_run0 0 0 0 7 (114682256781360) false = box23791_12_gram16_left := by decide +kernel

private def box23791_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram16_run0 0 0 0 7 (114682256781360) true).map Grid.toRows)
private def box23791_12_gram16_right : Option (Grid 12) := box23791_12_gram16_rightRows.map Grid.ofRows
private theorem box23791_12_gram16_right_eq : splitChild? row23791Orientation.signs box23791_12_gram16_run0 0 0 0 7 (114682256781360) true = box23791_12_gram16_right := by decide +kernel

private def box23791_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram16_left.bind (run row23791Orientation.signs 12 0x428184717460642142515481438184718761746076207120))).map Grid.toRows)
private def box23791_12_gram17_run0 : Option (Grid 12) := box23791_12_gram17_run0Rows.map Grid.ofRows
private theorem box23791_12_gram17_run0_eq : (box23791_12_gram16_left.bind (run row23791Orientation.signs 12 0x428184717460642142515481438184718761746076207120)) = box23791_12_gram17_run0 := by decide +kernel

private theorem box23791_12_gram17_run : box23791_12_gram16_left.bind (run row23791Orientation.signs 12 0x428184717460642142515481438184718761746076207120) = box23791_12_gram17_run0 :=
  box23791_12_gram17_run0_eq

private def box23791_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram17_run0 0 0 1 2 (80515125125508) false).map Grid.toRows)
private def box23791_12_gram17_left : Option (Grid 12) := box23791_12_gram17_leftRows.map Grid.ofRows
private theorem box23791_12_gram17_left_eq : splitChild? row23791Orientation.signs box23791_12_gram17_run0 0 0 1 2 (80515125125508) false = box23791_12_gram17_left := by decide +kernel

private def box23791_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram17_run0 0 0 1 2 (80515125125508) true).map Grid.toRows)
private def box23791_12_gram17_right : Option (Grid 12) := box23791_12_gram17_rightRows.map Grid.ofRows
private theorem box23791_12_gram17_right_eq : splitChild? row23791Orientation.signs box23791_12_gram17_run0 0 0 1 2 (80515125125508) true = box23791_12_gram17_right := by decide +kernel

private def box23791_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram17_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a072a391a671a2419031a297a1764273a69297629162923143217620a29791869283427398639753956291626352615260527532743281324371826192315321432150217320712042103210))).map Grid.toRows)
private def box23791_12_gram18_run0 : Option (Grid 12) := box23791_12_gram18_run0Rows.map Grid.ofRows
private theorem box23791_12_gram18_run0_eq : (box23791_12_gram17_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a072a391a671a2419031a297a1764273a69297629162923143217620a29791869283427398639753956291626352615260527532743281324371826192315321432150217320712042103210)) = box23791_12_gram18_run0 := by decide +kernel

private def box23791_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram18_run0.bind (run row23791Orientation.signs 10 0xa096a076a693a372a072a391a671a2419031a297))).map Grid.toRows)
private def box23791_12_gram18_run32 : Option (Grid 12) := box23791_12_gram18_run32Rows.map Grid.ofRows
private theorem box23791_12_gram18_run32_eq : (box23791_12_gram18_run0.bind (run row23791Orientation.signs 10 0xa096a076a693a372a072a391a671a2419031a297)) = box23791_12_gram18_run32 := by decide +kernel

private theorem box23791_12_gram18_run : box23791_12_gram17_left.bind (run row23791Orientation.signs 42 0xa096a076a693a372a072a391a671a2419031a297a1764273a69297629162923143217620a29791869283427398639753956291626352615260527532743281324371826192315321432150217320712042103210) = box23791_12_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0xa096a076a693a372a072a391a671a2419031a297a1764273a69297629162923143217620a29791869283427398639753956291626352615260527532743281324371826192315321432150217320712042103210 box23791_12_gram18_run0_eq (box23791_12_gram18_run32_eq)

def box23791_12_gram18 : Tree 12 := .close 42 0xa096a076a693a372a072a391a671a2419031a297a1764273a69297629162923143217620a29791869283427398639753956291626352615260527532743281324371826192315321432150217320712042103210
private theorem box23791_12_gram18_checked : box23791_12_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram18_run (by decide +kernel)

private def box23791_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram17_right.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692976291624371806174514251923163217620a2979186928398639753956291626352615260527532813254814381847182619231872153215021732071203210))).map Grid.toRows)
private def box23791_12_gram19_run0 : Option (Grid 12) := box23791_12_gram19_run0Rows.map Grid.ofRows
private theorem box23791_12_gram19_run0_eq : (box23791_12_gram17_right.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692976291624371806174514251923163217620a2979186928398639753956291626352615260527532813254814381847182619231872153215021732071203210)) = box23791_12_gram19_run0 := by decide +kernel

private def box23791_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram19_run0.bind (run row23791Orientation.signs 15 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692))).map Grid.toRows)
private def box23791_12_gram19_run32 : Option (Grid 12) := box23791_12_gram19_run32Rows.map Grid.ofRows
private theorem box23791_12_gram19_run32_eq : (box23791_12_gram19_run0.bind (run row23791Orientation.signs 15 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692)) = box23791_12_gram19_run32 := by decide +kernel

private theorem box23791_12_gram19_run : box23791_12_gram17_right.bind (run row23791Orientation.signs 47 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692976291624371806174514251923163217620a2979186928398639753956291626352615260527532813254814381847182619231872153215021732071203210) = box23791_12_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692976291624371806174514251923163217620a2979186928398639753956291626352615260527532813254814381847182619231872153215021732071203210 box23791_12_gram19_run0_eq (box23791_12_gram19_run32_eq)

def box23791_12_gram19 : Tree 12 := .close 47 0xa096a076a693a372a391a671a071a241a297a1769283908342739863a692976291624371806174514251923163217620a2979186928398639753956291626352615260527532813254814381847182619231872153215021732071203210
private theorem box23791_12_gram19_checked : box23791_12_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram19_run (by decide +kernel)

def box23791_12_gram17 : Tree 12 := .split 12 0x428184717460642142515481438184718761746076207120 1 2 (80515125125508) box23791_12_gram18 box23791_12_gram19
private theorem box23791_12_gram17_checked : box23791_12_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram17_run box23791_12_gram17_left_eq box23791_12_gram17_right_eq box23791_12_gram18_checked box23791_12_gram19_checked

private theorem box23791_12_gram20_run : box23791_12_gram16_right.bind (run row23791Orientation.signs 0 0x0) = box23791_12_gram16_right :=
  run_from_zero row23791Orientation.signs 0 box23791_12_gram16_right

private def box23791_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram16_right 0 0 1 2 (80515125125508) false).map Grid.toRows)
private def box23791_12_gram20_left : Option (Grid 12) := box23791_12_gram20_leftRows.map Grid.ofRows
private theorem box23791_12_gram20_left_eq : splitChild? row23791Orientation.signs box23791_12_gram16_right 0 0 1 2 (80515125125508) false = box23791_12_gram20_left := by decide +kernel

private def box23791_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_12_gram16_right 0 0 1 2 (80515125125508) true).map Grid.toRows)
private def box23791_12_gram20_right : Option (Grid 12) := box23791_12_gram20_rightRows.map Grid.ofRows
private theorem box23791_12_gram20_right_eq : splitChild? row23791Orientation.signs box23791_12_gram16_right 0 0 1 2 (80515125125508) true = box23791_12_gram20_right := by decide +kernel

private def box23791_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram20_left.bind (run row23791Orientation.signs 20 0x92a7a296928398639762a67182619231632176209186986391626352615260529231502171203210))).map Grid.toRows)
private def box23791_12_gram21_run0 : Option (Grid 12) := box23791_12_gram21_run0Rows.map Grid.ofRows
private theorem box23791_12_gram21_run0_eq : (box23791_12_gram20_left.bind (run row23791Orientation.signs 20 0x92a7a296928398639762a67182619231632176209186986391626352615260529231502171203210)) = box23791_12_gram21_run0 := by decide +kernel

private theorem box23791_12_gram21_run : box23791_12_gram20_left.bind (run row23791Orientation.signs 20 0x92a7a296928398639762a67182619231632176209186986391626352615260529231502171203210) = box23791_12_gram21_run0 :=
  box23791_12_gram21_run0_eq

def box23791_12_gram21 : Tree 12 := .close 20 0x92a7a296928398639762a67182619231632176209186986391626352615260529231502171203210
private theorem box23791_12_gram21_checked : box23791_12_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_12_gram21_run (by decide +kernel)

private def box23791_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_12_gram20_right.bind (run row23791Orientation.signs 27 0x32a7a396a296a692a671a297a17692839863975395629231632176209186928398636352615260527532732153215021732071203210))).map Grid.toRows)
private def box23791_12_gram22_run0 : Option (Grid 12) := box23791_12_gram22_run0Rows.map Grid.ofRows
private theorem box23791_12_gram22_run0_eq : (box23791_12_gram20_right.bind (run row23791Orientation.signs 27 0x32a7a396a296a692a671a297a17692839863975395629231632176209186928398636352615260527532732153215021732071203210)) = box23791_12_gram22_run0 := by decide +kernel

private theorem box23791_12_gram22_run : box23791_12_gram20_right.bind (run row23791Orientation.signs 27 0x32a7a396a296a692a671a297a17692839863975395629231632176209186928398636352615260527532732153215021732071203210) = box23791_12_gram22_run0 :=
  box23791_12_gram22_run0_eq

def box23791_12_gram22 : Tree 12 := .close 27 0x32a7a396a296a692a671a297a17692839863975395629231632176209186928398636352615260527532732153215021732071203210
private theorem box23791_12_gram22_checked : box23791_12_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box23791_12_gram22_run (by decide +kernel)

def box23791_12_gram20 : Tree 12 := .split 0 0x0 1 2 (80515125125508) box23791_12_gram21 box23791_12_gram22
private theorem box23791_12_gram20_checked : box23791_12_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram20_run box23791_12_gram20_left_eq box23791_12_gram20_right_eq box23791_12_gram21_checked box23791_12_gram22_checked

def box23791_12_gram16 : Tree 12 := .split 17 0x92839162853281326481826192316421918698636352615260528132632150213210 0 7 (114682256781360) box23791_12_gram17 box23791_12_gram20
private theorem box23791_12_gram16_checked : box23791_12_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram16_run box23791_12_gram16_left_eq box23791_12_gram16_right_eq box23791_12_gram17_checked box23791_12_gram20_checked

def box23791_12_gram14 : Tree 12 := .split 2 0x81328261 1 2 (74040922521740) box23791_12_gram15 box23791_12_gram16
private theorem box23791_12_gram14_checked : box23791_12_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_12_gram14_run box23791_12_gram14_left_eq box23791_12_gram14_right_eq box23791_12_gram15_checked box23791_12_gram16_checked

def box23791_12_gram6 : Tree 12 := .split 6 0x321021606052502161204210 0 7 (104248012546958) box23791_12_gram7 box23791_12_gram14
theorem box23791_12_gram6_checked : box23791_12_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_12_gram6_run box23791_12_gram6_left_eq box23791_12_gram6_right_eq box23791_12_gram7_checked box23791_12_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
