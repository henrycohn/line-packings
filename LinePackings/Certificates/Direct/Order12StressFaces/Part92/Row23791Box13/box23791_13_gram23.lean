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
private def box23791_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram5_right.bind (run row23791Orientation.signs 32 0x81328261806142517182615260528132548143814281826150212130321061528532813282612130321061528132803282612130321021303210615221303210))).map Grid.toRows)
private def box23791_13_gram23_run0 : Option (Grid 12) := box23791_13_gram23_run0Rows.map Grid.ofRows
private theorem box23791_13_gram23_run0_eq : (box23791_13_gram5_right.bind (run row23791Orientation.signs 32 0x81328261806142517182615260528132548143814281826150212130321061528532813282612130321061528132803282612130321021303210615221303210)) = box23791_13_gram23_run0 := by decide +kernel

private theorem box23791_13_gram23_run : box23791_13_gram5_right.bind (run row23791Orientation.signs 32 0x81328261806142517182615260528132548143814281826150212130321061528532813282612130321061528132803282612130321021303210615221303210) = box23791_13_gram23_run0 :=
  box23791_13_gram23_run0_eq

private def box23791_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram23_run0 0 0 0 7 (105290053273949) false).map Grid.toRows)
private def box23791_13_gram23_left : Option (Grid 12) := box23791_13_gram23_leftRows.map Grid.ofRows
private theorem box23791_13_gram23_left_eq : splitChild? row23791Orientation.signs box23791_13_gram23_run0 0 0 0 7 (105290053273949) false = box23791_13_gram23_left := by decide +kernel

private def box23791_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram23_run0 0 0 0 7 (105290053273949) true).map Grid.toRows)
private def box23791_13_gram23_right : Option (Grid 12) := box23791_13_gram23_rightRows.map Grid.ofRows
private theorem box23791_13_gram23_right_eq : splitChild? row23791Orientation.signs box23791_13_gram23_run0 0 0 0 7 (105290053273949) true = box23791_13_gram23_right := by decide +kernel

private def box23791_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram23_left.bind (run row23791Orientation.signs 4 0x8421768187207120))).map Grid.toRows)
private def box23791_13_gram24_run0 : Option (Grid 12) := box23791_13_gram24_run0Rows.map Grid.ofRows
private theorem box23791_13_gram24_run0_eq : (box23791_13_gram23_left.bind (run row23791Orientation.signs 4 0x8421768187207120)) = box23791_13_gram24_run0 := by decide +kernel

private theorem box23791_13_gram24_run : box23791_13_gram23_left.bind (run row23791Orientation.signs 4 0x8421768187207120) = box23791_13_gram24_run0 :=
  box23791_13_gram24_run0_eq

private def box23791_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram24_run0 0 0 0 7 (94923070898156) false).map Grid.toRows)
private def box23791_13_gram24_left : Option (Grid 12) := box23791_13_gram24_leftRows.map Grid.ofRows
private theorem box23791_13_gram24_left_eq : splitChild? row23791Orientation.signs box23791_13_gram24_run0 0 0 0 7 (94923070898156) false = box23791_13_gram24_left := by decide +kernel

private def box23791_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram24_run0 0 0 0 7 (94923070898156) true).map Grid.toRows)
private def box23791_13_gram24_right : Option (Grid 12) := box23791_13_gram24_rightRows.map Grid.ofRows
private theorem box23791_13_gram24_right_eq : splitChild? row23791Orientation.signs box23791_13_gram24_run0 0 0 0 7 (94923070898156) true = box23791_13_gram24_right := by decide +kernel

private def box23791_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram24_left.bind (run row23791Orientation.signs 20 0x10a7a096a671a697a176a076a072607276817180976087207620a697807260727681976076207120))).map Grid.toRows)
private def box23791_13_gram25_run0 : Option (Grid 12) := box23791_13_gram25_run0Rows.map Grid.ofRows
private theorem box23791_13_gram25_run0_eq : (box23791_13_gram24_left.bind (run row23791Orientation.signs 20 0x10a7a096a671a697a176a076a072607276817180976087207620a697807260727681976076207120)) = box23791_13_gram25_run0 := by decide +kernel

private theorem box23791_13_gram25_run : box23791_13_gram24_left.bind (run row23791Orientation.signs 20 0x10a7a096a671a697a176a076a072607276817180976087207620a697807260727681976076207120) = box23791_13_gram25_run0 :=
  box23791_13_gram25_run0_eq

def box23791_13_gram25 : Tree 12 := .close 20 0x10a7a096a671a697a176a076a072607276817180976087207620a697807260727681976076207120
private theorem box23791_13_gram25_checked : box23791_13_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram25_run (by decide +kernel)

private def box23791_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram24_right.bind (run row23791Orientation.signs 2 0x74807620))).map Grid.toRows)
private def box23791_13_gram26_run0 : Option (Grid 12) := box23791_13_gram26_run0Rows.map Grid.ofRows
private theorem box23791_13_gram26_run0_eq : (box23791_13_gram24_right.bind (run row23791Orientation.signs 2 0x74807620)) = box23791_13_gram26_run0 := by decide +kernel

private theorem box23791_13_gram26_run : box23791_13_gram24_right.bind (run row23791Orientation.signs 2 0x74807620) = box23791_13_gram26_run0 :=
  box23791_13_gram26_run0_eq

private def box23791_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram26_run0 0 0 1 2 (97051552652159) false).map Grid.toRows)
private def box23791_13_gram26_left : Option (Grid 12) := box23791_13_gram26_leftRows.map Grid.ofRows
private theorem box23791_13_gram26_left_eq : splitChild? row23791Orientation.signs box23791_13_gram26_run0 0 0 1 2 (97051552652159) false = box23791_13_gram26_left := by decide +kernel

private def box23791_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram26_run0 0 0 1 2 (97051552652159) true).map Grid.toRows)
private def box23791_13_gram26_right : Option (Grid 12) := box23791_13_gram26_rightRows.map Grid.ofRows
private theorem box23791_13_gram26_right_eq : splitChild? row23791Orientation.signs box23791_13_gram26_run0 0 0 1 2 (97051552652159) true = box23791_13_gram26_right := by decide +kernel

private def box23791_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram26_left.bind (run row23791Orientation.signs 32 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a0769083a0729762916276814371a0718761806192317620a697a2979186928398639753738263526152605275328132768143818471826153215021732071203210))).map Grid.toRows)
private def box23791_13_gram27_run0 : Option (Grid 12) := box23791_13_gram27_run0Rows.map Grid.ofRows
private theorem box23791_13_gram27_run0_eq : (box23791_13_gram26_left.bind (run row23791Orientation.signs 32 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a0769083a0729762916276814371a0718761806192317620a697a2979186928398639753738263526152605275328132768143818471826153215021732071203210)) = box23791_13_gram27_run0 := by decide +kernel

private def box23791_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram27_run0.bind (run row23791Orientation.signs 23 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a076))).map Grid.toRows)
private def box23791_13_gram27_run32 : Option (Grid 12) := box23791_13_gram27_run32Rows.map Grid.ofRows
private theorem box23791_13_gram27_run32_eq : (box23791_13_gram27_run0.bind (run row23791Orientation.signs 23 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a076)) = box23791_13_gram27_run32 := by decide +kernel

private theorem box23791_13_gram27_run : box23791_13_gram26_left.bind (run row23791Orientation.signs 55 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a0769083a0729762916276814371a0718761806192317620a697a2979186928398639753738263526152605275328132768143818471826153215021732071203210) = box23791_13_gram27_run32 :=
  run_from_eq row23791Orientation.signs 32 23 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a0769083a0729762916276814371a0718761806192317620a697a2979186928398639753738263526152605275328132768143818471826153215021732071203210 box23791_13_gram27_run0_eq (box23791_13_gram27_run32_eq)

def box23791_13_gram27 : Tree 12 := .close 55 0x81a7a895a875a893a5739562a53285327532a3919861a5618561a54154319231a69091a7a697a197a376a176a0769083a0729762916276814371a0718761806192317620a697a2979186928398639753738263526152605275328132768143818471826153215021732071203210
private theorem box23791_13_gram27_checked : box23791_13_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram27_run (by decide +kernel)

private def box23791_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram26_right.bind (run row23791Orientation.signs 32 0x871071a991a79186a1769863a6929762923121307620712063103210a2979186928398639753738271826352615260527532813280327681532150212130732071203210))).map Grid.toRows)
private def box23791_13_gram28_run0 : Option (Grid 12) := box23791_13_gram28_run0Rows.map Grid.ofRows
private theorem box23791_13_gram28_run0_eq : (box23791_13_gram26_right.bind (run row23791Orientation.signs 32 0x871071a991a79186a1769863a6929762923121307620712063103210a2979186928398639753738271826352615260527532813280327681532150212130732071203210)) = box23791_13_gram28_run0 := by decide +kernel

private def box23791_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram28_run0.bind (run row23791Orientation.signs 2 0x871071a9))).map Grid.toRows)
private def box23791_13_gram28_run32 : Option (Grid 12) := box23791_13_gram28_run32Rows.map Grid.ofRows
private theorem box23791_13_gram28_run32_eq : (box23791_13_gram28_run0.bind (run row23791Orientation.signs 2 0x871071a9)) = box23791_13_gram28_run32 := by decide +kernel

private theorem box23791_13_gram28_run : box23791_13_gram26_right.bind (run row23791Orientation.signs 34 0x871071a991a79186a1769863a6929762923121307620712063103210a2979186928398639753738271826352615260527532813280327681532150212130732071203210) = box23791_13_gram28_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x871071a991a79186a1769863a6929762923121307620712063103210a2979186928398639753738271826352615260527532813280327681532150212130732071203210 box23791_13_gram28_run0_eq (box23791_13_gram28_run32_eq)

def box23791_13_gram28 : Tree 12 := .close 34 0x871071a991a79186a1769863a6929762923121307620712063103210a2979186928398639753738271826352615260527532813280327681532150212130732071203210
private theorem box23791_13_gram28_checked : box23791_13_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram28_run (by decide +kernel)

def box23791_13_gram26 : Tree 12 := .split 2 0x74807620 1 2 (97051552652159) box23791_13_gram27 box23791_13_gram28
private theorem box23791_13_gram26_checked : box23791_13_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram26_run box23791_13_gram26_left_eq box23791_13_gram26_right_eq box23791_13_gram27_checked box23791_13_gram28_checked

def box23791_13_gram24 : Tree 12 := .split 4 0x8421768187207120 0 7 (94923070898156) box23791_13_gram25 box23791_13_gram26
private theorem box23791_13_gram24_checked : box23791_13_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram24_run box23791_13_gram24_left_eq box23791_13_gram24_right_eq box23791_13_gram25_checked box23791_13_gram26_checked

private theorem box23791_13_gram29_run : box23791_13_gram23_right.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram23_right :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram23_right

private def box23791_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram23_right 0 0 0 7 (115657035649742) false).map Grid.toRows)
private def box23791_13_gram29_left : Option (Grid 12) := box23791_13_gram29_leftRows.map Grid.ofRows
private theorem box23791_13_gram29_left_eq : splitChild? row23791Orientation.signs box23791_13_gram23_right 0 0 0 7 (115657035649742) false = box23791_13_gram29_left := by decide +kernel

private def box23791_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram23_right 0 0 0 7 (115657035649742) true).map Grid.toRows)
private def box23791_13_gram29_right : Option (Grid 12) := box23791_13_gram29_rightRows.map Grid.ofRows
private theorem box23791_13_gram29_right_eq : splitChild? row23791Orientation.signs box23791_13_gram23_right 0 0 0 7 (115657035649742) true = box23791_13_gram29_right := by decide +kernel

private def box23791_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram29_left.bind (run row23791Orientation.signs 2 0x74327320))).map Grid.toRows)
private def box23791_13_gram30_run0 : Option (Grid 12) := box23791_13_gram30_run0Rows.map Grid.ofRows
private theorem box23791_13_gram30_run0_eq : (box23791_13_gram29_left.bind (run row23791Orientation.signs 2 0x74327320)) = box23791_13_gram30_run0 := by decide +kernel

private theorem box23791_13_gram30_run : box23791_13_gram29_left.bind (run row23791Orientation.signs 2 0x74327320) = box23791_13_gram30_run0 :=
  box23791_13_gram30_run0_eq

private def box23791_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram30_run0 0 0 1 2 (97051552652159) false).map Grid.toRows)
private def box23791_13_gram30_left : Option (Grid 12) := box23791_13_gram30_leftRows.map Grid.ofRows
private theorem box23791_13_gram30_left_eq : splitChild? row23791Orientation.signs box23791_13_gram30_run0 0 0 1 2 (97051552652159) false = box23791_13_gram30_left := by decide +kernel

private def box23791_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram30_run0 0 0 1 2 (97051552652159) true).map Grid.toRows)
private def box23791_13_gram30_right : Option (Grid 12) := box23791_13_gram30_rightRows.map Grid.ofRows
private theorem box23791_13_gram30_right_eq : splitChild? row23791Orientation.signs box23791_13_gram30_run0 0 0 1 2 (97051552652159) true = box23791_13_gram30_right := by decide +kernel

private def box23791_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram30_left.bind (run row23791Orientation.signs 32 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a072916243718561826180619231432197609186928390839162813264814281847182618061745142519231762091869283986363526152605275328132872173215321502171203210))).map Grid.toRows)
private def box23791_13_gram31_run0 : Option (Grid 12) := box23791_13_gram31_run0Rows.map Grid.ofRows
private theorem box23791_13_gram31_run0_eq : (box23791_13_gram30_left.bind (run row23791Orientation.signs 32 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a072916243718561826180619231432197609186928390839162813264814281847182618061745142519231762091869283986363526152605275328132872173215321502171203210)) = box23791_13_gram31_run0 := by decide +kernel

private def box23791_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram31_run0.bind (run row23791Orientation.signs 32 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a0729162437185618261))).map Grid.toRows)
private def box23791_13_gram31_run32 : Option (Grid 12) := box23791_13_gram31_run32Rows.map Grid.ofRows
private theorem box23791_13_gram31_run32_eq : (box23791_13_gram31_run0.bind (run row23791Orientation.signs 32 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a0729162437185618261)) = box23791_13_gram31_run32 := by decide +kernel

private def box23791_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram31_run32.bind (run row23791Orientation.signs 18 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532))).map Grid.toRows)
private def box23791_13_gram31_run64 : Option (Grid 12) := box23791_13_gram31_run64Rows.map Grid.ofRows
private theorem box23791_13_gram31_run64_eq : (box23791_13_gram31_run32.bind (run row23791Orientation.signs 18 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532)) = box23791_13_gram31_run64 := by decide +kernel

private theorem box23791_13_gram31_run : box23791_13_gram30_left.bind (run row23791Orientation.signs 82 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a072916243718561826180619231432197609186928390839162813264814281847182618061745142519231762091869283986363526152605275328132872173215321502171203210) = box23791_13_gram31_run64 :=
  run_from_eq row23791Orientation.signs 32 50 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a072916243718561826180619231432197609186928390839162813264814281847182618061745142519231762091869283986363526152605275328132872173215321502171203210 box23791_13_gram31_run0_eq (run_from_eq row23791Orientation.signs 32 18 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a0729162437185618261 box23791_13_gram31_run32_eq (box23791_13_gram31_run64_eq))

def box23791_13_gram31 : Tree 12 := .close 82 0xa4717461745176a064a054a0a590a670a160a64071a8a076a875a593a5629562a8328532a861a261a0614051a5416421a690a176a076a893a693a375a572a0714251a541a297a176a6925432813292319760a297928390834273a072916243718561826180619231432197609186928390839162813264814281847182618061745142519231762091869283986363526152605275328132872173215321502171203210
private theorem box23791_13_gram31_checked : box23791_13_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram31_run (by decide +kernel)

private def box23791_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram30_right.bind (run row23791Orientation.signs 32 0x709697a5a541549094a7a597a1769083a692a572976280617451923176203210a297958691869283986397536352615260528532753281327681732153215021213071203210))).map Grid.toRows)
private def box23791_13_gram32_run0 : Option (Grid 12) := box23791_13_gram32_run0Rows.map Grid.ofRows
private theorem box23791_13_gram32_run0_eq : (box23791_13_gram30_right.bind (run row23791Orientation.signs 32 0x709697a5a541549094a7a597a1769083a692a572976280617451923176203210a297958691869283986397536352615260528532753281327681732153215021213071203210)) = box23791_13_gram32_run0 := by decide +kernel

private def box23791_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram32_run0.bind (run row23791Orientation.signs 3 0x709697a5a541))).map Grid.toRows)
private def box23791_13_gram32_run32 : Option (Grid 12) := box23791_13_gram32_run32Rows.map Grid.ofRows
private theorem box23791_13_gram32_run32_eq : (box23791_13_gram32_run0.bind (run row23791Orientation.signs 3 0x709697a5a541)) = box23791_13_gram32_run32 := by decide +kernel

private theorem box23791_13_gram32_run : box23791_13_gram30_right.bind (run row23791Orientation.signs 35 0x709697a5a541549094a7a597a1769083a692a572976280617451923176203210a297958691869283986397536352615260528532753281327681732153215021213071203210) = box23791_13_gram32_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x709697a5a541549094a7a597a1769083a692a572976280617451923176203210a297958691869283986397536352615260528532753281327681732153215021213071203210 box23791_13_gram32_run0_eq (box23791_13_gram32_run32_eq)

def box23791_13_gram32 : Tree 12 := .close 35 0x709697a5a541549094a7a597a1769083a692a572976280617451923176203210a297958691869283986397536352615260528532753281327681732153215021213071203210
private theorem box23791_13_gram32_checked : box23791_13_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram32_run (by decide +kernel)

def box23791_13_gram30 : Tree 12 := .split 2 0x74327320 1 2 (97051552652159) box23791_13_gram31 box23791_13_gram32
private theorem box23791_13_gram30_checked : box23791_13_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box23791_13_gram30_run box23791_13_gram30_left_eq box23791_13_gram30_right_eq box23791_13_gram31_checked box23791_13_gram32_checked

private def box23791_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram29_right.bind (run row23791Orientation.signs 2 0x74327320))).map Grid.toRows)
private def box23791_13_gram33_run0 : Option (Grid 12) := box23791_13_gram33_run0Rows.map Grid.ofRows
private theorem box23791_13_gram33_run0_eq : (box23791_13_gram29_right.bind (run row23791Orientation.signs 2 0x74327320)) = box23791_13_gram33_run0 := by decide +kernel

private theorem box23791_13_gram33_run : box23791_13_gram29_right.bind (run row23791Orientation.signs 2 0x74327320) = box23791_13_gram33_run0 :=
  box23791_13_gram33_run0_eq

private def box23791_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram33_run0 0 0 1 2 (97051552652159) false).map Grid.toRows)
private def box23791_13_gram33_left : Option (Grid 12) := box23791_13_gram33_leftRows.map Grid.ofRows
private theorem box23791_13_gram33_left_eq : splitChild? row23791Orientation.signs box23791_13_gram33_run0 0 0 1 2 (97051552652159) false = box23791_13_gram33_left := by decide +kernel

private def box23791_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram33_run0 0 0 1 2 (97051552652159) true).map Grid.toRows)
private def box23791_13_gram33_right : Option (Grid 12) := box23791_13_gram33_rightRows.map Grid.ofRows
private theorem box23791_13_gram33_right_eq : splitChild? row23791Orientation.signs box23791_13_gram33_run0 0 0 1 2 (97051552652159) true = box23791_13_gram33_right := by decide +kernel

private def box23791_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram33_left.bind (run row23791Orientation.signs 32 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261b273b382813264718261649094a7b287958690838732853281328261806174517620986397536352615260527532813264818261872173215321502171203210))).map Grid.toRows)
private def box23791_13_gram34_run0 : Option (Grid 12) := box23791_13_gram34_run0Rows.map Grid.ofRows
private theorem box23791_13_gram34_run0_eq : (box23791_13_gram33_left.bind (run row23791Orientation.signs 32 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261b273b382813264718261649094a7b287958690838732853281328261806174517620986397536352615260527532813264818261872173215321502171203210)) = box23791_13_gram34_run0 := by decide +kernel

private def box23791_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram34_run0.bind (run row23791Orientation.signs 32 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261))).map Grid.toRows)
private def box23791_13_gram34_run32 : Option (Grid 12) := box23791_13_gram34_run32Rows.map Grid.ofRows
private theorem box23791_13_gram34_run32_eq : (box23791_13_gram34_run0.bind (run row23791Orientation.signs 32 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261)) = box23791_13_gram34_run32 := by decide +kernel

private def box23791_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram34_run32.bind (run row23791Orientation.signs 9 0x217071b4b164b182b68164816471762171b4))).map Grid.toRows)
private def box23791_13_gram34_run64 : Option (Grid 12) := box23791_13_gram34_run64Rows.map Grid.ofRows
private theorem box23791_13_gram34_run64_eq : (box23791_13_gram34_run32.bind (run row23791Orientation.signs 9 0x217071b4b164b182b68164816471762171b4)) = box23791_13_gram34_run64 := by decide +kernel

private theorem box23791_13_gram34_run : box23791_13_gram33_left.bind (run row23791Orientation.signs 73 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261b273b382813264718261649094a7b287958690838732853281328261806174517620986397536352615260527532813264818261872173215321502171203210) = box23791_13_gram34_run64 :=
  run_from_eq row23791Orientation.signs 32 41 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261b273b382813264718261649094a7b287958690838732853281328261806174517620986397536352615260527532813264818261872173215321502171203210 box23791_13_gram34_run0_eq (run_from_eq row23791Orientation.signs 32 9 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261 box23791_13_gram34_run32_eq (box23791_13_gram34_run64_eq))

def box23791_13_gram34 : Tree 12 := .close 73 0x217071b4b164b182b68164816471762171b4b164b27384b2b382b182b6816481649094a7b184b273975384b2b382745142514051b273b38284325432b2734273b3824371b273b3824321b273b38282614261b273b382813264718261649094a7b287958690838732853281328261806174517620986397536352615260527532813264818261872173215321502171203210
private theorem box23791_13_gram34_checked : box23791_13_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box23791_13_gram34_run (by decide +kernel)

private def box23791_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram33_right.bind (run row23791Orientation.signs 32 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a6929162635261528132a032a07182618061745192318721732153212130762071203210a29795869186928398639753635261526052853275328132732153215021213071203210))).map Grid.toRows)
private def box23791_13_gram35_run0 : Option (Grid 12) := box23791_13_gram35_run0Rows.map Grid.ofRows
private theorem box23791_13_gram35_run0_eq : (box23791_13_gram33_right.bind (run row23791Orientation.signs 32 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a6929162635261528132a032a07182618061745192318721732153212130762071203210a29795869186928398639753635261526052853275328132732153215021213071203210)) = box23791_13_gram35_run0 := by decide +kernel

private def box23791_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram35_run0.bind (run row23791Orientation.signs 27 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a692916263526152))).map Grid.toRows)
private def box23791_13_gram35_run32 : Option (Grid 12) := box23791_13_gram35_run32Rows.map Grid.ofRows
private theorem box23791_13_gram35_run32_eq : (box23791_13_gram35_run0.bind (run row23791Orientation.signs 27 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a692916263526152)) = box23791_13_gram35_run32 := by decide +kernel

private theorem box23791_13_gram35_run : box23791_13_gram33_right.bind (run row23791Orientation.signs 59 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a6929162635261528132a032a07182618061745192318721732153212130762071203210a29795869186928398639753635261526052853275328132732153215021213071203210) = box23791_13_gram35_run32 :=
  run_from_eq row23791Orientation.signs 32 27 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a6929162635261528132a032a07182618061745192318721732153212130762071203210a29795869186928398639753635261526052853275328132732153215021213071203210 box23791_13_gram35_run0_eq (box23791_13_gram35_run32_eq)

def box23791_13_gram35 : Tree 12 := .close 59 0x81a7a8758732a532a391a861a56185618261a541a890a690549094a7a297a197a896a176a0769283908398639753a6929162635261528132a032a07182618061745192318721732153212130762071203210a29795869186928398639753635261526052853275328132732153215021213071203210
private theorem box23791_13_gram35_checked : box23791_13_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box23791_13_gram35_run (by decide +kernel)

def box23791_13_gram33 : Tree 12 := .split 2 0x74327320 1 2 (97051552652159) box23791_13_gram34 box23791_13_gram35
private theorem box23791_13_gram33_checked : box23791_13_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram33_run box23791_13_gram33_left_eq box23791_13_gram33_right_eq box23791_13_gram34_checked box23791_13_gram35_checked

def box23791_13_gram29 : Tree 12 := .split 0 0x0 0 7 (115657035649742) box23791_13_gram30 box23791_13_gram33
private theorem box23791_13_gram29_checked : box23791_13_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram29_run box23791_13_gram29_left_eq box23791_13_gram29_right_eq box23791_13_gram30_checked box23791_13_gram33_checked

def box23791_13_gram23 : Tree 12 := .split 32 0x81328261806142517182615260528132548143814281826150212130321061528532813282612130321061528132803282612130321021303210615221303210 0 7 (105290053273949) box23791_13_gram24 box23791_13_gram29
theorem box23791_13_gram23_checked : box23791_13_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_13_gram23_run box23791_13_gram23_left_eq box23791_13_gram23_right_eq box23791_13_gram24_checked box23791_13_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
