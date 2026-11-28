module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13.Bounds

/-! # Gram checks for row 23791 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram5_left.bind (run row23791Orientation.signs 5 0x85323210605250212160))).map Grid.toRows)
private def box23791_13_gram6_run0 : Option (Grid 12) := box23791_13_gram6_run0Rows.map Grid.ofRows
private theorem box23791_13_gram6_run0_eq : (box23791_13_gram5_left.bind (run row23791Orientation.signs 5 0x85323210605250212160)) = box23791_13_gram6_run0 := by decide +kernel

private theorem box23791_13_gram6_run : box23791_13_gram5_left.bind (run row23791Orientation.signs 5 0x85323210605250212160) = box23791_13_gram6_run0 :=
  box23791_13_gram6_run0_eq

private def box23791_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram6_run0 0 0 0 7 (105290053273949) false).map Grid.toRows)
private def box23791_13_gram6_left : Option (Grid 12) := box23791_13_gram6_leftRows.map Grid.ofRows
private theorem box23791_13_gram6_left_eq : splitChild? row23791Orientation.signs box23791_13_gram6_run0 0 0 0 7 (105290053273949) false = box23791_13_gram6_left := by decide +kernel

private def box23791_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram6_run0 0 0 0 7 (105290053273949) true).map Grid.toRows)
private def box23791_13_gram6_right : Option (Grid 12) := box23791_13_gram6_rightRows.map Grid.ofRows
private theorem box23791_13_gram6_right_eq : splitChild? row23791Orientation.signs box23791_13_gram6_run0 0 0 0 7 (105290053273949) true = box23791_13_gram6_right := by decide +kernel

private def box23791_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram6_left.bind (run row23791Orientation.signs 3 0x738264815481))).map Grid.toRows)
private def box23791_13_gram7_run0 : Option (Grid 12) := box23791_13_gram7_run0Rows.map Grid.ofRows
private theorem box23791_13_gram7_run0_eq : (box23791_13_gram6_left.bind (run row23791Orientation.signs 3 0x738264815481)) = box23791_13_gram7_run0 := by decide +kernel

private theorem box23791_13_gram7_run : box23791_13_gram6_left.bind (run row23791Orientation.signs 3 0x738264815481) = box23791_13_gram7_run0 :=
  box23791_13_gram7_run0_eq

private def box23791_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram7_run0 0 0 1 2 (74949481568753) false).map Grid.toRows)
private def box23791_13_gram7_left : Option (Grid 12) := box23791_13_gram7_leftRows.map Grid.ofRows
private theorem box23791_13_gram7_left_eq : splitChild? row23791Orientation.signs box23791_13_gram7_run0 0 0 1 2 (74949481568753) false = box23791_13_gram7_left := by decide +kernel

private def box23791_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram7_run0 0 0 1 2 (74949481568753) true).map Grid.toRows)
private def box23791_13_gram7_right : Option (Grid 12) := box23791_13_gram7_rightRows.map Grid.ofRows
private theorem box23791_13_gram7_right_eq : splitChild? row23791Orientation.signs box23791_13_gram7_run0 0 0 1 2 (74949481568753) true = box23791_13_gram7_right := by decide +kernel

private def box23791_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram7_left.bind (run row23791Orientation.signs 32 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a8938193928342739863738297629162605243714361826142614351923164215321502164705470746071602160762073206410631091868193928398634382916263526052753282617351325192316321502191602160712061204210))).map Grid.toRows)
private def box23791_13_gram8_run0 : Option (Grid 12) := box23791_13_gram8_run0Rows.map Grid.ofRows
private theorem box23791_13_gram8_run0_eq : (box23791_13_gram7_left.bind (run row23791Orientation.signs 32 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a8938193928342739863738297629162605243714361826142614351923164215321502164705470746071602160762073206410631091868193928398634382916263526052753282617351325192316321502191602160712061204210)) = box23791_13_gram8_run0 := by decide +kernel

private def box23791_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram8_run0.bind (run row23791Orientation.signs 32 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a89381939283427398637382976291626052437143618261426143519231))).map Grid.toRows)
private def box23791_13_gram8_run32 : Option (Grid 12) := box23791_13_gram8_run32Rows.map Grid.ofRows
private theorem box23791_13_gram8_run32_eq : (box23791_13_gram8_run0.bind (run row23791Orientation.signs 32 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a89381939283427398637382976291626052437143618261426143519231)) = box23791_13_gram8_run32 := by decide +kernel

private def box23791_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram8_run32.bind (run row23791Orientation.signs 5 0x71a991a79186a17671a4))).map Grid.toRows)
private def box23791_13_gram8_run64 : Option (Grid 12) := box23791_13_gram8_run64Rows.map Grid.ofRows
private theorem box23791_13_gram8_run64_eq : (box23791_13_gram8_run32.bind (run row23791Orientation.signs 5 0x71a991a79186a17671a4)) = box23791_13_gram8_run64 := by decide +kernel

private theorem box23791_13_gram8_run : box23791_13_gram7_left.bind (run row23791Orientation.signs 69 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a8938193928342739863738297629162605243714361826142614351923164215321502164705470746071602160762073206410631091868193928398634382916263526052753282617351325192316321502191602160712061204210) = box23791_13_gram8_run64 :=
  run_from_eq row23791Orientation.signs 32 37 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a8938193928342739863738297629162605243714361826142614351923164215321502164705470746071602160762073206410631091868193928398634382916263526052753282617351325192316321502191602160712061204210 box23791_13_gram8_run0_eq (run_from_eq row23791Orientation.signs 32 5 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a89381939283427398637382976291626052437143618261426143519231 box23791_13_gram8_run32_eq (box23791_13_gram8_run64_eq))

def box23791_13_gram8 : Tree 12 := .close 69 0x71a991a79186a17671a49863a692a182976271627432a841923176218421432121607620631071a9a2979186a8938193928342739863738297629162605243714361826142614351923164215321502164705470746071602160762073206410631091868193928398634382916263526052753282617351325192316321502191602160712061204210
private theorem box23791_13_gram8_checked : box23791_13_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram8_run (by decide +kernel)

private def box23791_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram7_right.bind (run row23791Orientation.signs 26 0x73827182923191869283916281328261923191869283916281328261923191869283986381328261632163526152605250213210))).map Grid.toRows)
private def box23791_13_gram9_run0 : Option (Grid 12) := box23791_13_gram9_run0Rows.map Grid.ofRows
private theorem box23791_13_gram9_run0_eq : (box23791_13_gram7_right.bind (run row23791Orientation.signs 26 0x73827182923191869283916281328261923191869283916281328261923191869283986381328261632163526152605250213210)) = box23791_13_gram9_run0 := by decide +kernel

private theorem box23791_13_gram9_run : box23791_13_gram7_right.bind (run row23791Orientation.signs 26 0x73827182923191869283916281328261923191869283916281328261923191869283986381328261632163526152605250213210) = box23791_13_gram9_run0 :=
  box23791_13_gram9_run0_eq

private def box23791_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram9_run0 0 0 0 7 (94923070898156) false).map Grid.toRows)
private def box23791_13_gram9_left : Option (Grid 12) := box23791_13_gram9_leftRows.map Grid.ofRows
private theorem box23791_13_gram9_left_eq : splitChild? row23791Orientation.signs box23791_13_gram9_run0 0 0 0 7 (94923070898156) false = box23791_13_gram9_left := by decide +kernel

private def box23791_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram9_run0 0 0 0 7 (94923070898156) true).map Grid.toRows)
private def box23791_13_gram9_right : Option (Grid 12) := box23791_13_gram9_rightRows.map Grid.ofRows
private theorem box23791_13_gram9_right_eq : splitChild? row23791Orientation.signs box23791_13_gram9_run0 0 0 0 7 (94923070898156) true = box23791_13_gram9_right := by decide +kernel

private def box23791_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram9_left.bind (run row23791Orientation.signs 14 0xa296a273a391a67171a991a7a176a697a29797627681762073207120))).map Grid.toRows)
private def box23791_13_gram10_run0 : Option (Grid 12) := box23791_13_gram10_run0Rows.map Grid.ofRows
private theorem box23791_13_gram10_run0_eq : (box23791_13_gram9_left.bind (run row23791Orientation.signs 14 0xa296a273a391a67171a991a7a176a697a29797627681762073207120)) = box23791_13_gram10_run0 := by decide +kernel

private theorem box23791_13_gram10_run : box23791_13_gram9_left.bind (run row23791Orientation.signs 14 0xa296a273a391a67171a991a7a176a697a29797627681762073207120) = box23791_13_gram10_run0 :=
  box23791_13_gram10_run0_eq

def box23791_13_gram10 : Tree 12 := .close 14 0xa296a273a391a67171a991a7a176a697a29797627681762073207120
private theorem box23791_13_gram10_checked : box23791_13_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram10_run (by decide +kernel)

private def box23791_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram9_right.bind (run row23791Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23791_13_gram11_run0 : Option (Grid 12) := box23791_13_gram11_run0Rows.map Grid.ofRows
private theorem box23791_13_gram11_run0_eq : (box23791_13_gram9_right.bind (run row23791Orientation.signs 1 0x7620)) = box23791_13_gram11_run0 := by decide +kernel

private theorem box23791_13_gram11_run : box23791_13_gram9_right.bind (run row23791Orientation.signs 1 0x7620) = box23791_13_gram11_run0 :=
  box23791_13_gram11_run0_eq

private def box23791_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram11_run0 0 0 1 2 (81374020355050) false).map Grid.toRows)
private def box23791_13_gram11_left : Option (Grid 12) := box23791_13_gram11_leftRows.map Grid.ofRows
private theorem box23791_13_gram11_left_eq : splitChild? row23791Orientation.signs box23791_13_gram11_run0 0 0 1 2 (81374020355050) false = box23791_13_gram11_left := by decide +kernel

private def box23791_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram11_run0 0 0 1 2 (81374020355050) true).map Grid.toRows)
private def box23791_13_gram11_right : Option (Grid 12) := box23791_13_gram11_rightRows.map Grid.ofRows
private theorem box23791_13_gram11_right_eq : splitChild? row23791Orientation.signs box23791_13_gram11_run0 0 0 1 2 (81374020355050) true = box23791_13_gram11_right := by decide +kernel

private def box23791_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram11_left.bind (run row23791Orientation.signs 32 0x76a1a6717621a69071a991a7a697a1979186a176a0769083a692a0729762916281328261806192317620a29791869283986397629162635261526052a07192316321502171203210))).map Grid.toRows)
private def box23791_13_gram12_run0 : Option (Grid 12) := box23791_13_gram12_run0Rows.map Grid.ofRows
private theorem box23791_13_gram12_run0_eq : (box23791_13_gram11_left.bind (run row23791Orientation.signs 32 0x76a1a6717621a69071a991a7a697a1979186a176a0769083a692a0729762916281328261806192317620a29791869283986397629162635261526052a07192316321502171203210)) = box23791_13_gram12_run0 := by decide +kernel

private def box23791_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram12_run0.bind (run row23791Orientation.signs 4 0x76a1a6717621a690))).map Grid.toRows)
private def box23791_13_gram12_run32 : Option (Grid 12) := box23791_13_gram12_run32Rows.map Grid.ofRows
private theorem box23791_13_gram12_run32_eq : (box23791_13_gram12_run0.bind (run row23791Orientation.signs 4 0x76a1a6717621a690)) = box23791_13_gram12_run32 := by decide +kernel

private theorem box23791_13_gram12_run : box23791_13_gram11_left.bind (run row23791Orientation.signs 36 0x76a1a6717621a69071a991a7a697a1979186a176a0769083a692a0729762916281328261806192317620a29791869283986397629162635261526052a07192316321502171203210) = box23791_13_gram12_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0x76a1a6717621a69071a991a7a697a1979186a176a0769083a692a0729762916281328261806192317620a29791869283986397629162635261526052a07192316321502171203210 box23791_13_gram12_run0_eq (box23791_13_gram12_run32_eq)

def box23791_13_gram12 : Tree 12 := .close 36 0x76a1a6717621a69071a991a7a697a1979186a176a0769083a692a0729762916281328261806192317620a29791869283986397629162635261526052a07192316321502171203210
private theorem box23791_13_gram12_checked : box23791_13_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram12_run (by decide +kernel)

private def box23791_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram11_right.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a1979186a176a07690839863a6927182a0729762916281327681a07182618061923163217620a297918692839863975391626352615260527532813253215021732071203210))).map Grid.toRows)
private def box23791_13_gram13_run0 : Option (Grid 12) := box23791_13_gram13_run0Rows.map Grid.ofRows
private theorem box23791_13_gram13_run0_eq : (box23791_13_gram11_right.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a697a1979186a176a07690839863a6927182a0729762916281327681a07182618061923163217620a297918692839863975391626352615260527532813253215021732071203210)) = box23791_13_gram13_run0 := by decide +kernel

private def box23791_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram13_run0.bind (run row23791Orientation.signs 9 0xa6717621a69071a991a7a697a1979186a176))).map Grid.toRows)
private def box23791_13_gram13_run32 : Option (Grid 12) := box23791_13_gram13_run32Rows.map Grid.ofRows
private theorem box23791_13_gram13_run32_eq : (box23791_13_gram13_run0.bind (run row23791Orientation.signs 9 0xa6717621a69071a991a7a697a1979186a176)) = box23791_13_gram13_run32 := by decide +kernel

private theorem box23791_13_gram13_run : box23791_13_gram11_right.bind (run row23791Orientation.signs 41 0xa6717621a69071a991a7a697a1979186a176a07690839863a6927182a0729762916281327681a07182618061923163217620a297918692839863975391626352615260527532813253215021732071203210) = box23791_13_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xa6717621a69071a991a7a697a1979186a176a07690839863a6927182a0729762916281327681a07182618061923163217620a297918692839863975391626352615260527532813253215021732071203210 box23791_13_gram13_run0_eq (box23791_13_gram13_run32_eq)

def box23791_13_gram13 : Tree 12 := .close 41 0xa6717621a69071a991a7a697a1979186a176a07690839863a6927182a0729762916281327681a07182618061923163217620a297918692839863975391626352615260527532813253215021732071203210
private theorem box23791_13_gram13_checked : box23791_13_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram13_run (by decide +kernel)

def box23791_13_gram11 : Tree 12 := .split 1 0x7620 1 2 (81374020355050) box23791_13_gram12 box23791_13_gram13
private theorem box23791_13_gram11_checked : box23791_13_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram11_run box23791_13_gram11_left_eq box23791_13_gram11_right_eq box23791_13_gram12_checked box23791_13_gram13_checked

def box23791_13_gram9 : Tree 12 := .split 26 0x73827182923191869283916281328261923191869283916281328261923191869283986381328261632163526152605250213210 0 7 (94923070898156) box23791_13_gram10 box23791_13_gram11
private theorem box23791_13_gram9_checked : box23791_13_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram9_run box23791_13_gram9_left_eq box23791_13_gram9_right_eq box23791_13_gram10_checked box23791_13_gram11_checked

def box23791_13_gram7 : Tree 12 := .split 3 0x738264815481 1 2 (74949481568753) box23791_13_gram8 box23791_13_gram9
private theorem box23791_13_gram7_checked : box23791_13_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram7_run box23791_13_gram7_left_eq box23791_13_gram7_right_eq box23791_13_gram8_checked box23791_13_gram9_checked

private def box23791_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram6_right.bind (run row23791Orientation.signs 1 0x6481))).map Grid.toRows)
private def box23791_13_gram14_run0 : Option (Grid 12) := box23791_13_gram14_run0Rows.map Grid.ofRows
private theorem box23791_13_gram14_run0_eq : (box23791_13_gram6_right.bind (run row23791Orientation.signs 1 0x6481)) = box23791_13_gram14_run0 := by decide +kernel

private theorem box23791_13_gram14_run : box23791_13_gram6_right.bind (run row23791Orientation.signs 1 0x6481) = box23791_13_gram14_run0 :=
  box23791_13_gram14_run0_eq

private def box23791_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram14_run0 0 0 1 2 (74949481568753) false).map Grid.toRows)
private def box23791_13_gram14_left : Option (Grid 12) := box23791_13_gram14_leftRows.map Grid.ofRows
private theorem box23791_13_gram14_left_eq : splitChild? row23791Orientation.signs box23791_13_gram14_run0 0 0 1 2 (74949481568753) false = box23791_13_gram14_left := by decide +kernel

private def box23791_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram14_run0 0 0 1 2 (74949481568753) true).map Grid.toRows)
private def box23791_13_gram14_right : Option (Grid 12) := box23791_13_gram14_rightRows.map Grid.ofRows
private theorem box23791_13_gram14_right_eq : splitChild? row23791Orientation.signs box23791_13_gram14_run0 0 0 1 2 (74949481568753) true = box23791_13_gram14_right := by decide +kernel

private def box23791_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram14_left.bind (run row23791Orientation.signs 32 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a78296918681939283908398639762916260528261806192315021746021607620732064106310918681939283986391636352605282613251632150219160216061204210))).map Grid.toRows)
private def box23791_13_gram15_run0 : Option (Grid 12) := box23791_13_gram15_run0Rows.map Grid.ofRows
private theorem box23791_13_gram15_run0_eq : (box23791_13_gram14_left.bind (run row23791Orientation.signs 32 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a78296918681939283908398639762916260528261806192315021746021607620732064106310918681939283986391636352605282613251632150219160216061204210)) = box23791_13_gram15_run0 := by decide +kernel

private def box23791_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram15_run0.bind (run row23791Orientation.signs 32 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a782969186))).map Grid.toRows)
private def box23791_13_gram15_run32 : Option (Grid 12) := box23791_13_gram15_run32Rows.map Grid.ofRows
private theorem box23791_13_gram15_run32_eq : (box23791_13_gram15_run0.bind (run row23791Orientation.signs 32 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a782969186)) = box23791_13_gram15_run32 := by decide +kernel

private def box23791_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram15_run32.bind (run row23791Orientation.signs 10 0xa096a07690839863a671a690716076206310a176))).map Grid.toRows)
private def box23791_13_gram15_run64 : Option (Grid 12) := box23791_13_gram15_run64Rows.map Grid.ofRows
private theorem box23791_13_gram15_run64_eq : (box23791_13_gram15_run32.bind (run row23791Orientation.signs 10 0xa096a07690839863a671a690716076206310a176)) = box23791_13_gram15_run64 := by decide +kernel

private theorem box23791_13_gram15_run : box23791_13_gram14_left.bind (run row23791Orientation.signs 74 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a78296918681939283908398639762916260528261806192315021746021607620732064106310918681939283986391636352605282613251632150219160216061204210) = box23791_13_gram15_run64 :=
  run_from_eq row23791Orientation.signs 32 42 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a78296918681939283908398639762916260528261806192315021746021607620732064106310918681939283986391636352605282613251632150219160216061204210 box23791_13_gram15_run0_eq (run_from_eq row23791Orientation.signs 32 10 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a782969186 box23791_13_gram15_run32_eq (box23791_13_gram15_run64_eq))

def box23791_13_gram15 : Tree 12 := .close 74 0xa096a07690839863a671a690716076206310a176a07671a4a69260527432a241a297a1764273a692a0727321432197604260a297928390839863647180619231502164909760716021607620631094a78296918681939283908398639762916260528261806192315021746021607620732064106310918681939283986391636352605282613251632150219160216061204210
private theorem box23791_13_gram15_checked : box23791_13_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram15_run (by decide +kernel)

private def box23791_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram14_right.bind (run row23791Orientation.signs 14 0x92839162826192319186928398638132826163526152813263213210))).map Grid.toRows)
private def box23791_13_gram16_run0 : Option (Grid 12) := box23791_13_gram16_run0Rows.map Grid.ofRows
private theorem box23791_13_gram16_run0_eq : (box23791_13_gram14_right.bind (run row23791Orientation.signs 14 0x92839162826192319186928398638132826163526152813263213210)) = box23791_13_gram16_run0 := by decide +kernel

private theorem box23791_13_gram16_run : box23791_13_gram14_right.bind (run row23791Orientation.signs 14 0x92839162826192319186928398638132826163526152813263213210) = box23791_13_gram16_run0 :=
  box23791_13_gram16_run0_eq

private def box23791_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_run0 0 0 0 7 (115657035649742) false).map Grid.toRows)
private def box23791_13_gram16_left : Option (Grid 12) := box23791_13_gram16_leftRows.map Grid.ofRows
private theorem box23791_13_gram16_left_eq : splitChild? row23791Orientation.signs box23791_13_gram16_run0 0 0 0 7 (115657035649742) false = box23791_13_gram16_left := by decide +kernel

private def box23791_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_run0 0 0 0 7 (115657035649742) true).map Grid.toRows)
private def box23791_13_gram16_right : Option (Grid 12) := box23791_13_gram16_rightRows.map Grid.ofRows
private theorem box23791_13_gram16_right_eq : splitChild? row23791Orientation.signs box23791_13_gram16_run0 0 0 0 7 (115657035649742) true = box23791_13_gram16_right := by decide +kernel

private theorem box23791_13_gram17_run : box23791_13_gram16_left.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram16_left :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram16_left

private def box23791_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_left 0 0 1 2 (81374020355050) false).map Grid.toRows)
private def box23791_13_gram17_left : Option (Grid 12) := box23791_13_gram17_leftRows.map Grid.ofRows
private theorem box23791_13_gram17_left_eq : splitChild? row23791Orientation.signs box23791_13_gram16_left 0 0 1 2 (81374020355050) false = box23791_13_gram17_left := by decide +kernel

private def box23791_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_left 0 0 1 2 (81374020355050) true).map Grid.toRows)
private def box23791_13_gram17_right : Option (Grid 12) := box23791_13_gram17_rightRows.map Grid.ofRows
private theorem box23791_13_gram17_right_eq : splitChild? row23791Orientation.signs box23791_13_gram16_left 0 0 1 2 (81374020355050) true = box23791_13_gram17_right := by decide +kernel

private def box23791_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram17_left.bind (run row23791Orientation.signs 32 0xa287a896a296a692a67182619231a297a17692839863a69297629162923163217620a297918692839863975395629162635261526052753282619231872153215021732071203210))).map Grid.toRows)
private def box23791_13_gram18_run0 : Option (Grid 12) := box23791_13_gram18_run0Rows.map Grid.ofRows
private theorem box23791_13_gram18_run0_eq : (box23791_13_gram17_left.bind (run row23791Orientation.signs 32 0xa287a896a296a692a67182619231a297a17692839863a69297629162923163217620a297918692839863975395629162635261526052753282619231872153215021732071203210)) = box23791_13_gram18_run0 := by decide +kernel

private def box23791_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram18_run0.bind (run row23791Orientation.signs 4 0xa287a896a296a692))).map Grid.toRows)
private def box23791_13_gram18_run32 : Option (Grid 12) := box23791_13_gram18_run32Rows.map Grid.ofRows
private theorem box23791_13_gram18_run32_eq : (box23791_13_gram18_run0.bind (run row23791Orientation.signs 4 0xa287a896a296a692)) = box23791_13_gram18_run32 := by decide +kernel

private theorem box23791_13_gram18_run : box23791_13_gram17_left.bind (run row23791Orientation.signs 36 0xa287a896a296a692a67182619231a297a17692839863a69297629162923163217620a297918692839863975395629162635261526052753282619231872153215021732071203210) = box23791_13_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0xa287a896a296a692a67182619231a297a17692839863a69297629162923163217620a297918692839863975395629162635261526052753282619231872153215021732071203210 box23791_13_gram18_run0_eq (box23791_13_gram18_run32_eq)

def box23791_13_gram18 : Tree 12 := .close 36 0xa287a896a296a692a67182619231a297a17692839863a69297629162923163217620a297918692839863975395629162635261526052753282619231872153215021732071203210
private theorem box23791_13_gram18_checked : box23791_13_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram18_run (by decide +kernel)

private def box23791_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram17_right.bind (run row23791Orientation.signs 30 0xa287a896a296a6718261a1769863a692923163217620a297918692839863975395629162635261526052753281329231872153215021732071203210))).map Grid.toRows)
private def box23791_13_gram19_run0 : Option (Grid 12) := box23791_13_gram19_run0Rows.map Grid.ofRows
private theorem box23791_13_gram19_run0_eq : (box23791_13_gram17_right.bind (run row23791Orientation.signs 30 0xa287a896a296a6718261a1769863a692923163217620a297918692839863975395629162635261526052753281329231872153215021732071203210)) = box23791_13_gram19_run0 := by decide +kernel

private theorem box23791_13_gram19_run : box23791_13_gram17_right.bind (run row23791Orientation.signs 30 0xa287a896a296a6718261a1769863a692923163217620a297918692839863975395629162635261526052753281329231872153215021732071203210) = box23791_13_gram19_run0 :=
  box23791_13_gram19_run0_eq

def box23791_13_gram19 : Tree 12 := .close 30 0xa287a896a296a6718261a1769863a692923163217620a297918692839863975395629162635261526052753281329231872153215021732071203210
private theorem box23791_13_gram19_checked : box23791_13_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram19_run (by decide +kernel)

def box23791_13_gram17 : Tree 12 := .split 0 0x0 1 2 (81374020355050) box23791_13_gram18 box23791_13_gram19
private theorem box23791_13_gram17_checked : box23791_13_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram17_run box23791_13_gram17_left_eq box23791_13_gram17_right_eq box23791_13_gram18_checked box23791_13_gram19_checked

private theorem box23791_13_gram20_run : box23791_13_gram16_right.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram16_right :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram16_right

private def box23791_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_right 0 0 1 2 (81374020355050) false).map Grid.toRows)
private def box23791_13_gram20_left : Option (Grid 12) := box23791_13_gram20_leftRows.map Grid.ofRows
private theorem box23791_13_gram20_left_eq : splitChild? row23791Orientation.signs box23791_13_gram16_right 0 0 1 2 (81374020355050) false = box23791_13_gram20_left := by decide +kernel

private def box23791_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram16_right 0 0 1 2 (81374020355050) true).map Grid.toRows)
private def box23791_13_gram20_right : Option (Grid 12) := box23791_13_gram20_rightRows.map Grid.ofRows
private theorem box23791_13_gram20_right_eq : splitChild? row23791Orientation.signs box23791_13_gram16_right 0 0 1 2 (81374020355050) true = box23791_13_gram20_right := by decide +kernel

private def box23791_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram20_left.bind (run row23791Orientation.signs 27 0x913292a7a296975395629162a67192317620918692839863916263526152605275328132826192317321632153215021732071203210))).map Grid.toRows)
private def box23791_13_gram21_run0 : Option (Grid 12) := box23791_13_gram21_run0Rows.map Grid.ofRows
private theorem box23791_13_gram21_run0_eq : (box23791_13_gram20_left.bind (run row23791Orientation.signs 27 0x913292a7a296975395629162a67192317620918692839863916263526152605275328132826192317321632153215021732071203210)) = box23791_13_gram21_run0 := by decide +kernel

private theorem box23791_13_gram21_run : box23791_13_gram20_left.bind (run row23791Orientation.signs 27 0x913292a7a296975395629162a67192317620918692839863916263526152605275328132826192317321632153215021732071203210) = box23791_13_gram21_run0 :=
  box23791_13_gram21_run0_eq

def box23791_13_gram21 : Tree 12 := .close 27 0x913292a7a296975395629162a67192317620918692839863916263526152605275328132826192317321632153215021732071203210
private theorem box23791_13_gram21_checked : box23791_13_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram21_run (by decide +kernel)

private def box23791_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram20_right.bind (run row23791Orientation.signs 22 0x92a7a297a29697539562a67192319186a1769283986381327620635261526052753253215021732071203210))).map Grid.toRows)
private def box23791_13_gram22_run0 : Option (Grid 12) := box23791_13_gram22_run0Rows.map Grid.ofRows
private theorem box23791_13_gram22_run0_eq : (box23791_13_gram20_right.bind (run row23791Orientation.signs 22 0x92a7a297a29697539562a67192319186a1769283986381327620635261526052753253215021732071203210)) = box23791_13_gram22_run0 := by decide +kernel

private theorem box23791_13_gram22_run : box23791_13_gram20_right.bind (run row23791Orientation.signs 22 0x92a7a297a29697539562a67192319186a1769283986381327620635261526052753253215021732071203210) = box23791_13_gram22_run0 :=
  box23791_13_gram22_run0_eq

def box23791_13_gram22 : Tree 12 := .close 22 0x92a7a297a29697539562a67192319186a1769283986381327620635261526052753253215021732071203210
private theorem box23791_13_gram22_checked : box23791_13_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram22_run (by decide +kernel)

def box23791_13_gram20 : Tree 12 := .split 0 0x0 1 2 (81374020355050) box23791_13_gram21 box23791_13_gram22
private theorem box23791_13_gram20_checked : box23791_13_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram20_run box23791_13_gram20_left_eq box23791_13_gram20_right_eq box23791_13_gram21_checked box23791_13_gram22_checked

def box23791_13_gram16 : Tree 12 := .split 14 0x92839162826192319186928398638132826163526152813263213210 0 7 (115657035649742) box23791_13_gram17 box23791_13_gram20
private theorem box23791_13_gram16_checked : box23791_13_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram16_run box23791_13_gram16_left_eq box23791_13_gram16_right_eq box23791_13_gram17_checked box23791_13_gram20_checked

def box23791_13_gram14 : Tree 12 := .split 1 0x6481 1 2 (74949481568753) box23791_13_gram15 box23791_13_gram16
private theorem box23791_13_gram14_checked : box23791_13_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram14_run box23791_13_gram14_left_eq box23791_13_gram14_right_eq box23791_13_gram15_checked box23791_13_gram16_checked

def box23791_13_gram6 : Tree 12 := .split 5 0x85323210605250212160 0 7 (105290053273949) box23791_13_gram7 box23791_13_gram14
theorem box23791_13_gram6_checked : box23791_13_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram6_run box23791_13_gram6_left_eq box23791_13_gram6_right_eq box23791_13_gram7_checked box23791_13_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
