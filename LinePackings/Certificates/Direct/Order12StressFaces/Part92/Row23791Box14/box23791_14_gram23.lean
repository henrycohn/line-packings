module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram5_right.bind (run row23791Orientation.signs 24 0x438142515481826180617182813242818261635261526052813282615021213032102130321061528132803221303210))).map Grid.toRows)
private def box23791_14_gram23_run0 : Option (Grid 12) := box23791_14_gram23_run0Rows.map Grid.ofRows
private theorem box23791_14_gram23_run0_eq : (box23791_14_gram5_right.bind (run row23791Orientation.signs 24 0x438142515481826180617182813242818261635261526052813282615021213032102130321061528132803221303210)) = box23791_14_gram23_run0 := by decide +kernel

private theorem box23791_14_gram23_run : box23791_14_gram5_right.bind (run row23791Orientation.signs 24 0x438142515481826180617182813242818261635261526052813282615021213032102130321061528132803221303210) = box23791_14_gram23_run0 :=
  box23791_14_gram23_run0_eq

private def box23791_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram23_run0 0 0 0 7 (106323831010668) false).map Grid.toRows)
private def box23791_14_gram23_left : Option (Grid 12) := box23791_14_gram23_leftRows.map Grid.ofRows
private theorem box23791_14_gram23_left_eq : splitChild? row23791Orientation.signs box23791_14_gram23_run0 0 0 0 7 (106323831010668) false = box23791_14_gram23_left := by decide +kernel

private def box23791_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram23_run0 0 0 0 7 (106323831010668) true).map Grid.toRows)
private def box23791_14_gram23_right : Option (Grid 12) := box23791_14_gram23_rightRows.map Grid.ofRows
private theorem box23791_14_gram23_right_eq : splitChild? row23791Orientation.signs box23791_14_gram23_run0 0 0 0 7 (106323831010668) true = box23791_14_gram23_right := by decide +kernel

private def box23791_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram23_left.bind (run row23791Orientation.signs 6 0x748076818421872073207120))).map Grid.toRows)
private def box23791_14_gram24_run0 : Option (Grid 12) := box23791_14_gram24_run0Rows.map Grid.ofRows
private theorem box23791_14_gram24_run0_eq : (box23791_14_gram23_left.bind (run row23791Orientation.signs 6 0x748076818421872073207120)) = box23791_14_gram24_run0 := by decide +kernel

private theorem box23791_14_gram24_run : box23791_14_gram23_left.bind (run row23791Orientation.signs 6 0x748076818421872073207120) = box23791_14_gram24_run0 :=
  box23791_14_gram24_run0_eq

private def box23791_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram24_run0 0 0 0 7 (96023284392056) false).map Grid.toRows)
private def box23791_14_gram24_left : Option (Grid 12) := box23791_14_gram24_leftRows.map Grid.ofRows
private theorem box23791_14_gram24_left_eq : splitChild? row23791Orientation.signs box23791_14_gram24_run0 0 0 0 7 (96023284392056) false = box23791_14_gram24_left := by decide +kernel

private def box23791_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram24_run0 0 0 0 7 (96023284392056) true).map Grid.toRows)
private def box23791_14_gram24_right : Option (Grid 12) := box23791_14_gram24_rightRows.map Grid.ofRows
private theorem box23791_14_gram24_right_eq : splitChild? row23791Orientation.signs box23791_14_gram24_run0 0 0 0 7 (96023284392056) true = box23791_14_gram24_right := by decide +kernel

private def box23791_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram24_left.bind (run row23791Orientation.signs 28 0xa287a896a296928398638732a671762073106310a697a297a17692839863607276817180976087207620a697807260727681976076207120))).map Grid.toRows)
private def box23791_14_gram25_run0 : Option (Grid 12) := box23791_14_gram25_run0Rows.map Grid.ofRows
private theorem box23791_14_gram25_run0_eq : (box23791_14_gram24_left.bind (run row23791Orientation.signs 28 0xa287a896a296928398638732a671762073106310a697a297a17692839863607276817180976087207620a697807260727681976076207120)) = box23791_14_gram25_run0 := by decide +kernel

private theorem box23791_14_gram25_run : box23791_14_gram24_left.bind (run row23791Orientation.signs 28 0xa287a896a296928398638732a671762073106310a697a297a17692839863607276817180976087207620a697807260727681976076207120) = box23791_14_gram25_run0 :=
  box23791_14_gram25_run0_eq

def box23791_14_gram25 : Tree 12 := .close 28 0xa287a896a296928398638732a671762073106310a697a297a17692839863607276817180976087207620a697807260727681976076207120
private theorem box23791_14_gram25_checked : box23791_14_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram25_run (by decide +kernel)

private theorem box23791_14_gram26_run : box23791_14_gram24_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram24_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram24_right

private def box23791_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram24_right 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram26_left : Option (Grid 12) := box23791_14_gram26_leftRows.map Grid.ofRows
private theorem box23791_14_gram26_left_eq : splitChild? row23791Orientation.signs box23791_14_gram24_right 0 0 1 2 (97816370442941) false = box23791_14_gram26_left := by decide +kernel

private def box23791_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram24_right 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram26_right : Option (Grid 12) := box23791_14_gram26_rightRows.map Grid.ofRows
private theorem box23791_14_gram26_right_eq : splitChild? row23791Orientation.signs box23791_14_gram24_right 0 0 1 2 (97816370442941) true = box23791_14_gram26_right := by decide +kernel

private def box23791_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram26_left.bind (run row23791Orientation.signs 32 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a0719760a6979083427373827182a0729762743281327681437182618061923143217620918698637182635261526052813242818471872153215021732071203210))).map Grid.toRows)
private def box23791_14_gram27_run0 : Option (Grid 12) := box23791_14_gram27_run0Rows.map Grid.ofRows
private theorem box23791_14_gram27_run0_eq : (box23791_14_gram26_left.bind (run row23791Orientation.signs 32 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a0719760a6979083427373827182a0729762743281327681437182618061923143217620918698637182635261526052813242818471872153215021732071203210)) = box23791_14_gram27_run0 := by decide +kernel

private def box23791_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram27_run0.bind (run row23791Orientation.signs 25 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a071))).map Grid.toRows)
private def box23791_14_gram27_run32 : Option (Grid 12) := box23791_14_gram27_run32Rows.map Grid.ofRows
private theorem box23791_14_gram27_run32_eq : (box23791_14_gram27_run0.bind (run row23791Orientation.signs 25 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a071)) = box23791_14_gram27_run32 := by decide +kernel

private theorem box23791_14_gram27_run : box23791_14_gram26_left.bind (run row23791Orientation.signs 57 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a0719760a6979083427373827182a0729762743281327681437182618061923143217620918698637182635261526052813242818471872153215021732071203210) = box23791_14_gram27_run32 :=
  run_from_eq row23791Orientation.signs 32 25 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a0719760a6979083427373827182a0729762743281327681437182618061923143217620918698637182635261526052813242818471872153215021732071203210 box23791_14_gram27_run0_eq (box23791_14_gram27_run32_eq)

def box23791_14_gram27 : Tree 12 := .close 57 0x709697a59083a57397629562753276a1a391a6719861a5618061a5419231a69091a7a6979186a176a076543276814371a0719760a6979083427373827182a0729762743281327681437182618061923143217620918698637182635261526052813242818471872153215021732071203210
private theorem box23791_14_gram27_checked : box23791_14_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram27_run (by decide +kernel)

private def box23791_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram26_right.bind (run row23791Orientation.signs 32 0xa671a690712071a991a7a6979186a176a07690839863a6927182a07263526152802197602130762071203210a297928390839863975363526052753281327681a07182615321802150212130732071203210))).map Grid.toRows)
private def box23791_14_gram28_run0 : Option (Grid 12) := box23791_14_gram28_run0Rows.map Grid.ofRows
private theorem box23791_14_gram28_run0_eq : (box23791_14_gram26_right.bind (run row23791Orientation.signs 32 0xa671a690712071a991a7a6979186a176a07690839863a6927182a07263526152802197602130762071203210a297928390839863975363526052753281327681a07182615321802150212130732071203210)) = box23791_14_gram28_run0 := by decide +kernel

private def box23791_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram28_run0.bind (run row23791Orientation.signs 9 0xa671a690712071a991a7a6979186a176a076))).map Grid.toRows)
private def box23791_14_gram28_run32 : Option (Grid 12) := box23791_14_gram28_run32Rows.map Grid.ofRows
private theorem box23791_14_gram28_run32_eq : (box23791_14_gram28_run0.bind (run row23791Orientation.signs 9 0xa671a690712071a991a7a6979186a176a076)) = box23791_14_gram28_run32 := by decide +kernel

private theorem box23791_14_gram28_run : box23791_14_gram26_right.bind (run row23791Orientation.signs 41 0xa671a690712071a991a7a6979186a176a07690839863a6927182a07263526152802197602130762071203210a297928390839863975363526052753281327681a07182615321802150212130732071203210) = box23791_14_gram28_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xa671a690712071a991a7a6979186a176a07690839863a6927182a07263526152802197602130762071203210a297928390839863975363526052753281327681a07182615321802150212130732071203210 box23791_14_gram28_run0_eq (box23791_14_gram28_run32_eq)

def box23791_14_gram28 : Tree 12 := .close 41 0xa671a690712071a991a7a6979186a176a07690839863a6927182a07263526152802197602130762071203210a297928390839863975363526052753281327681a07182615321802150212130732071203210
private theorem box23791_14_gram28_checked : box23791_14_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram28_run (by decide +kernel)

def box23791_14_gram26 : Tree 12 := .split 0 0x0 1 2 (97816370442941) box23791_14_gram27 box23791_14_gram28
private theorem box23791_14_gram26_checked : box23791_14_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram26_run box23791_14_gram26_left_eq box23791_14_gram26_right_eq box23791_14_gram27_checked box23791_14_gram28_checked

def box23791_14_gram24 : Tree 12 := .split 6 0x748076818421872073207120 0 7 (96023284392056) box23791_14_gram25 box23791_14_gram26
private theorem box23791_14_gram24_checked : box23791_14_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram24_run box23791_14_gram24_left_eq box23791_14_gram24_right_eq box23791_14_gram25_checked box23791_14_gram26_checked

private def box23791_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram23_right.bind (run row23791Orientation.signs 2 0x74327320))).map Grid.toRows)
private def box23791_14_gram29_run0 : Option (Grid 12) := box23791_14_gram29_run0Rows.map Grid.ofRows
private theorem box23791_14_gram29_run0_eq : (box23791_14_gram23_right.bind (run row23791Orientation.signs 2 0x74327320)) = box23791_14_gram29_run0 := by decide +kernel

private theorem box23791_14_gram29_run : box23791_14_gram23_right.bind (run row23791Orientation.signs 2 0x74327320) = box23791_14_gram29_run0 :=
  box23791_14_gram29_run0_eq

private def box23791_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram29_run0 0 0 0 7 (116624377629280) false).map Grid.toRows)
private def box23791_14_gram29_left : Option (Grid 12) := box23791_14_gram29_leftRows.map Grid.ofRows
private theorem box23791_14_gram29_left_eq : splitChild? row23791Orientation.signs box23791_14_gram29_run0 0 0 0 7 (116624377629280) false = box23791_14_gram29_left := by decide +kernel

private def box23791_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram29_run0 0 0 0 7 (116624377629280) true).map Grid.toRows)
private def box23791_14_gram29_right : Option (Grid 12) := box23791_14_gram29_rightRows.map Grid.ofRows
private theorem box23791_14_gram29_right_eq : splitChild? row23791Orientation.signs box23791_14_gram29_run0 0 0 0 7 (116624377629280) true = box23791_14_gram29_right := by decide +kernel

private def box23791_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram29_left.bind (run row23791Orientation.signs 2 0x74327320))).map Grid.toRows)
private def box23791_14_gram30_run0 : Option (Grid 12) := box23791_14_gram30_run0Rows.map Grid.ofRows
private theorem box23791_14_gram30_run0_eq : (box23791_14_gram29_left.bind (run row23791Orientation.signs 2 0x74327320)) = box23791_14_gram30_run0 := by decide +kernel

private theorem box23791_14_gram30_run : box23791_14_gram29_left.bind (run row23791Orientation.signs 2 0x74327320) = box23791_14_gram30_run0 :=
  box23791_14_gram30_run0_eq

private def box23791_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram30_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram30_left : Option (Grid 12) := box23791_14_gram30_leftRows.map Grid.ofRows
private theorem box23791_14_gram30_left_eq : splitChild? row23791Orientation.signs box23791_14_gram30_run0 0 0 1 2 (97816370442941) false = box23791_14_gram30_left := by decide +kernel

private def box23791_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram30_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram30_right : Option (Grid 12) := box23791_14_gram30_rightRows.map Grid.ofRows
private theorem box23791_14_gram30_right_eq : splitChild? row23791Orientation.signs box23791_14_gram30_run0 0 0 1 2 (97816370442941) true = box23791_14_gram30_right := by decide +kernel

private def box23791_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram30_left.bind (run row23791Orientation.signs 32 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a29792839083916285328132548143818261806192319760918692839083916285328132768185618261806192317620918692839863635261526052753281328261872173215321502171203210))).map Grid.toRows)
private def box23791_14_gram31_run0 : Option (Grid 12) := box23791_14_gram31_run0Rows.map Grid.ofRows
private theorem box23791_14_gram31_run0_eq : (box23791_14_gram30_left.bind (run row23791Orientation.signs 32 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a29792839083916285328132548143818261806192319760918692839083916285328132768185618261806192317620918692839863635261526052753281328261872173215321502171203210)) = box23791_14_gram31_run0 := by decide +kernel

private def box23791_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram31_run0.bind (run row23791Orientation.signs 24 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a297928390839162853281325481))).map Grid.toRows)
private def box23791_14_gram31_run32 : Option (Grid 12) := box23791_14_gram31_run32Rows.map Grid.ofRows
private theorem box23791_14_gram31_run32_eq : (box23791_14_gram31_run0.bind (run row23791Orientation.signs 24 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a297928390839162853281325481)) = box23791_14_gram31_run32 := by decide +kernel

private theorem box23791_14_gram31_run : box23791_14_gram30_left.bind (run row23791Orientation.signs 56 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a29792839083916285328132548143818261806192319760918692839083916285328132768185618261806192317620918692839863635261526052753281328261872173215321502171203210) = box23791_14_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 24 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a29792839083916285328132548143818261806192319760918692839083916285328132768185618261806192317620918692839863635261526052753281328261872173215321502171203210 box23791_14_gram31_run0_eq (box23791_14_gram31_run32_eq)

private def box23791_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram31_run32 0 0 0 7 (111474104319974) false).map Grid.toRows)
private def box23791_14_gram31_left : Option (Grid 12) := box23791_14_gram31_leftRows.map Grid.ofRows
private theorem box23791_14_gram31_left_eq : splitChild? row23791Orientation.signs box23791_14_gram31_run32 0 0 0 7 (111474104319974) false = box23791_14_gram31_left := by decide +kernel

private def box23791_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram31_run32 0 0 0 7 (111474104319974) true).map Grid.toRows)
private def box23791_14_gram31_right : Option (Grid 12) := box23791_14_gram31_rightRows.map Grid.ofRows
private theorem box23791_14_gram31_right_eq : splitChild? row23791Orientation.signs box23791_14_gram31_run32 0 0 0 7 (111474104319974) true = box23791_14_gram31_right := by decide +kernel

private def box23791_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram31_left.bind (run row23791Orientation.signs 16 0xa681a871a671a861a690a176a076a690a697a0767681a0718721976076207120))).map Grid.toRows)
private def box23791_14_gram32_run0 : Option (Grid 12) := box23791_14_gram32_run0Rows.map Grid.ofRows
private theorem box23791_14_gram32_run0_eq : (box23791_14_gram31_left.bind (run row23791Orientation.signs 16 0xa681a871a671a861a690a176a076a690a697a0767681a0718721976076207120)) = box23791_14_gram32_run0 := by decide +kernel

private theorem box23791_14_gram32_run : box23791_14_gram31_left.bind (run row23791Orientation.signs 16 0xa681a871a671a861a690a176a076a690a697a0767681a0718721976076207120) = box23791_14_gram32_run0 :=
  box23791_14_gram32_run0_eq

def box23791_14_gram32 : Tree 12 := .close 16 0xa681a871a671a861a690a176a076a690a697a0767681a0718721976076207120
private theorem box23791_14_gram32_checked : box23791_14_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram32_run (by decide +kernel)

private def box23791_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram31_right.bind (run row23791Orientation.signs 32 0xa67276a1a281a871a671a861a690a187a076a875a693a593a832a541a241a187a375a57254714251a541a890a297a176a0765473427375324371a0717451872173219760762073207120))).map Grid.toRows)
private def box23791_14_gram33_run0 : Option (Grid 12) := box23791_14_gram33_run0Rows.map Grid.ofRows
private theorem box23791_14_gram33_run0_eq : (box23791_14_gram31_right.bind (run row23791Orientation.signs 32 0xa67276a1a281a871a671a861a690a187a076a875a693a593a832a541a241a187a375a57254714251a541a890a297a176a0765473427375324371a0717451872173219760762073207120)) = box23791_14_gram33_run0 := by decide +kernel

private def box23791_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram33_run0.bind (run row23791Orientation.signs 5 0xa67276a1a281a871a671))).map Grid.toRows)
private def box23791_14_gram33_run32 : Option (Grid 12) := box23791_14_gram33_run32Rows.map Grid.ofRows
private theorem box23791_14_gram33_run32_eq : (box23791_14_gram33_run0.bind (run row23791Orientation.signs 5 0xa67276a1a281a871a671)) = box23791_14_gram33_run32 := by decide +kernel

private theorem box23791_14_gram33_run : box23791_14_gram31_right.bind (run row23791Orientation.signs 37 0xa67276a1a281a871a671a861a690a187a076a875a693a593a832a541a241a187a375a57254714251a541a890a297a176a0765473427375324371a0717451872173219760762073207120) = box23791_14_gram33_run32 :=
  run_from_eq row23791Orientation.signs 32 5 0xa67276a1a281a871a671a861a690a187a076a875a693a593a832a541a241a187a375a57254714251a541a890a297a176a0765473427375324371a0717451872173219760762073207120 box23791_14_gram33_run0_eq (box23791_14_gram33_run32_eq)

def box23791_14_gram33 : Tree 12 := .close 37 0xa67276a1a281a871a671a861a690a187a076a875a693a593a832a541a241a187a375a57254714251a541a890a297a176a0765473427375324371a0717451872173219760762073207120
private theorem box23791_14_gram33_checked : box23791_14_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram33_run (by decide +kernel)

def box23791_14_gram31 : Tree 12 := .split 56 0xa893a692a375a541a2979586a176a692a572a0728032768154818471745192319760a29792839083916285328132548143818261806192319760918692839083916285328132768185618261806192317620918692839863635261526052753281328261872173215321502171203210 0 7 (111474104319974) box23791_14_gram32 box23791_14_gram33
private theorem box23791_14_gram31_checked : box23791_14_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram31_run box23791_14_gram31_left_eq box23791_14_gram31_right_eq box23791_14_gram32_checked box23791_14_gram33_checked

private def box23791_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram30_right.bind (run row23791Orientation.signs 32 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572635285327532826180617451732153212130762071203210a2979586928398639753635261526052853275328132768154818521732153215021213071203210))).map Grid.toRows)
private def box23791_14_gram34_run0 : Option (Grid 12) := box23791_14_gram34_run0Rows.map Grid.ofRows
private theorem box23791_14_gram34_run0_eq : (box23791_14_gram30_right.bind (run row23791Orientation.signs 32 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572635285327532826180617451732153212130762071203210a2979586928398639753635261526052853275328132768154818521732153215021213071203210)) = box23791_14_gram34_run0 := by decide +kernel

private def box23791_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram34_run0.bind (run row23791Orientation.signs 15 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572))).map Grid.toRows)
private def box23791_14_gram34_run32 : Option (Grid 12) := box23791_14_gram34_run32Rows.map Grid.ofRows
private theorem box23791_14_gram34_run32_eq : (box23791_14_gram34_run0.bind (run row23791Orientation.signs 15 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572)) = box23791_14_gram34_run32 := by decide +kernel

private theorem box23791_14_gram34_run : box23791_14_gram30_right.bind (run row23791Orientation.signs 47 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572635285327532826180617451732153212130762071203210a2979586928398639753635261526052853275328132768154818521732153215021213071203210) = box23791_14_gram34_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572635285327532826180617451732153212130762071203210a2979586928398639753635261526052853275328132768154818521732153215021213071203210 box23791_14_gram34_run0_eq (box23791_14_gram34_run32_eq)

def box23791_14_gram34 : Tree 12 := .close 47 0x709697a5a541549094a7a597a19795869186a1769083986397537182a572635285327532826180617451732153212130762071203210a2979586928398639753635261526052853275328132768154818521732153215021213071203210
private theorem box23791_14_gram34_checked : box23791_14_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram34_run (by decide +kernel)

def box23791_14_gram30 : Tree 12 := .split 2 0x74327320 1 2 (97816370442941) box23791_14_gram31 box23791_14_gram34
private theorem box23791_14_gram30_checked : box23791_14_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram30_run box23791_14_gram30_left_eq box23791_14_gram30_right_eq box23791_14_gram31_checked box23791_14_gram34_checked

private theorem box23791_14_gram35_run : box23791_14_gram29_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram29_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram29_right

private def box23791_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram29_right 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram35_left : Option (Grid 12) := box23791_14_gram35_leftRows.map Grid.ofRows
private theorem box23791_14_gram35_left_eq : splitChild? row23791Orientation.signs box23791_14_gram29_right 0 0 1 2 (97816370442941) false = box23791_14_gram35_left := by decide +kernel

private def box23791_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram29_right 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram35_right : Option (Grid 12) := box23791_14_gram35_rightRows.map Grid.ofRows
private theorem box23791_14_gram35_right_eq : splitChild? row23791Orientation.signs box23791_14_gram29_right 0 0 1 2 (97816370442941) true = box23791_14_gram35_right := by decide +kernel

private def box23791_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram35_left.bind (run row23791Orientation.signs 32 0x923191629231b28795869083432191869283916287328532813280328261426180619231916281326471856182619231649094a79186928390839753b18281326481826180617451762095869863635261526052853275328132548182618521732153215021732071203210))).map Grid.toRows)
private def box23791_14_gram36_run0 : Option (Grid 12) := box23791_14_gram36_run0Rows.map Grid.ofRows
private theorem box23791_14_gram36_run0_eq : (box23791_14_gram35_left.bind (run row23791Orientation.signs 32 0x923191629231b28795869083432191869283916287328532813280328261426180619231916281326471856182619231649094a79186928390839753b18281326481826180617451762095869863635261526052853275328132548182618521732153215021732071203210)) = box23791_14_gram36_run0 := by decide +kernel

private def box23791_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram36_run0.bind (run row23791Orientation.signs 22 0x923191629231b287958690834321918692839162873285328132803282614261806192319162813264718561))).map Grid.toRows)
private def box23791_14_gram36_run32 : Option (Grid 12) := box23791_14_gram36_run32Rows.map Grid.ofRows
private theorem box23791_14_gram36_run32_eq : (box23791_14_gram36_run0.bind (run row23791Orientation.signs 22 0x923191629231b287958690834321918692839162873285328132803282614261806192319162813264718561)) = box23791_14_gram36_run32 := by decide +kernel

private theorem box23791_14_gram36_run : box23791_14_gram35_left.bind (run row23791Orientation.signs 54 0x923191629231b28795869083432191869283916287328532813280328261426180619231916281326471856182619231649094a79186928390839753b18281326481826180617451762095869863635261526052853275328132548182618521732153215021732071203210) = box23791_14_gram36_run32 :=
  run_from_eq row23791Orientation.signs 32 22 0x923191629231b28795869083432191869283916287328532813280328261426180619231916281326471856182619231649094a79186928390839753b18281326481826180617451762095869863635261526052853275328132548182618521732153215021732071203210 box23791_14_gram36_run0_eq (box23791_14_gram36_run32_eq)

private def box23791_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram36_run32 0 0 0 7 (121774650938586) false).map Grid.toRows)
private def box23791_14_gram36_left : Option (Grid 12) := box23791_14_gram36_leftRows.map Grid.ofRows
private theorem box23791_14_gram36_left_eq : splitChild? row23791Orientation.signs box23791_14_gram36_run32 0 0 0 7 (121774650938586) false = box23791_14_gram36_left := by decide +kernel

private def box23791_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram36_run32 0 0 0 7 (121774650938586) true).map Grid.toRows)
private def box23791_14_gram36_right : Option (Grid 12) := box23791_14_gram36_rightRows.map Grid.ofRows
private theorem box23791_14_gram36_right_eq : splitChild? row23791Orientation.signs box23791_14_gram36_run32 0 0 0 7 (121774650938586) true = box23791_14_gram36_right := by decide +kernel

private def box23791_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram36_left.bind (run row23791Orientation.signs 32 0xa986a693a382a372a281a871a671a861a690a176a076a875a693a593a832a541a187a375a541a890a176a076a893a693a832a375a071a541a176a692a0725471a297547397537532437174518721732176207120))).map Grid.toRows)
private def box23791_14_gram37_run0 : Option (Grid 12) := box23791_14_gram37_run0Rows.map Grid.ofRows
private theorem box23791_14_gram37_run0_eq : (box23791_14_gram36_left.bind (run row23791Orientation.signs 32 0xa986a693a382a372a281a871a671a861a690a176a076a875a693a593a832a541a187a375a541a890a176a076a893a693a832a375a071a541a176a692a0725471a297547397537532437174518721732176207120)) = box23791_14_gram37_run0 := by decide +kernel

private def box23791_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram37_run0.bind (run row23791Orientation.signs 10 0xa986a693a382a372a281a871a671a861a690a176))).map Grid.toRows)
private def box23791_14_gram37_run32 : Option (Grid 12) := box23791_14_gram37_run32Rows.map Grid.ofRows
private theorem box23791_14_gram37_run32_eq : (box23791_14_gram37_run0.bind (run row23791Orientation.signs 10 0xa986a693a382a372a281a871a671a861a690a176)) = box23791_14_gram37_run32 := by decide +kernel

private theorem box23791_14_gram37_run : box23791_14_gram36_left.bind (run row23791Orientation.signs 42 0xa986a693a382a372a281a871a671a861a690a176a076a875a693a593a832a541a187a375a541a890a176a076a893a693a832a375a071a541a176a692a0725471a297547397537532437174518721732176207120) = box23791_14_gram37_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0xa986a693a382a372a281a871a671a861a690a176a076a875a693a593a832a541a187a375a541a890a176a076a893a693a832a375a071a541a176a692a0725471a297547397537532437174518721732176207120 box23791_14_gram37_run0_eq (box23791_14_gram37_run32_eq)

def box23791_14_gram37 : Tree 12 := .close 42 0xa986a693a382a372a281a871a671a861a690a176a076a875a693a593a832a541a187a375a541a890a176a076a893a693a832a375a071a541a176a692a0725471a297547397537532437174518721732176207120
private theorem box23791_14_gram37_checked : box23791_14_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram37_run (by decide +kernel)

private def box23791_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram36_right.bind (run row23791Orientation.signs 32 0x721071b4b164b182b6816481b164b27384b2b382b6816481b184b27384b2b3824251b273b38284325471437174515473b2734273b38264714371b2717321762073207120))).map Grid.toRows)
private def box23791_14_gram38_run0 : Option (Grid 12) := box23791_14_gram38_run0Rows.map Grid.ofRows
private theorem box23791_14_gram38_run0_eq : (box23791_14_gram36_right.bind (run row23791Orientation.signs 32 0x721071b4b164b182b6816481b164b27384b2b382b6816481b184b27384b2b3824251b273b38284325471437174515473b2734273b38264714371b2717321762073207120)) = box23791_14_gram38_run0 := by decide +kernel

private def box23791_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram38_run0.bind (run row23791Orientation.signs 2 0x721071b4))).map Grid.toRows)
private def box23791_14_gram38_run32 : Option (Grid 12) := box23791_14_gram38_run32Rows.map Grid.ofRows
private theorem box23791_14_gram38_run32_eq : (box23791_14_gram38_run0.bind (run row23791Orientation.signs 2 0x721071b4)) = box23791_14_gram38_run32 := by decide +kernel

private theorem box23791_14_gram38_run : box23791_14_gram36_right.bind (run row23791Orientation.signs 34 0x721071b4b164b182b6816481b164b27384b2b382b6816481b184b27384b2b3824251b273b38284325471437174515473b2734273b38264714371b2717321762073207120) = box23791_14_gram38_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x721071b4b164b182b6816481b164b27384b2b382b6816481b184b27384b2b3824251b273b38284325471437174515473b2734273b38264714371b2717321762073207120 box23791_14_gram38_run0_eq (box23791_14_gram38_run32_eq)

def box23791_14_gram38 : Tree 12 := .close 34 0x721071b4b164b182b6816481b164b27384b2b382b6816481b184b27384b2b3824251b273b38284325471437174515473b2734273b38264714371b2717321762073207120
private theorem box23791_14_gram38_checked : box23791_14_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram38_run (by decide +kernel)

def box23791_14_gram36 : Tree 12 := .split 54 0x923191629231b28795869083432191869283916287328532813280328261426180619231916281326471856182619231649094a79186928390839753b18281326481826180617451762095869863635261526052853275328132548182618521732153215021732071203210 0 7 (121774650938586) box23791_14_gram37 box23791_14_gram38
private theorem box23791_14_gram36_checked : box23791_14_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram36_run box23791_14_gram36_left_eq box23791_14_gram36_right_eq box23791_14_gram37_checked box23791_14_gram38_checked

private def box23791_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram35_right.bind (run row23791Orientation.signs 32 0xa671a690a1607120a076a061a6902130a697a176a076908398639753a692a0726352a07180619231762071203210a29795869186928398639753635261526052853275327321532150212130732071203210))).map Grid.toRows)
private def box23791_14_gram39_run0 : Option (Grid 12) := box23791_14_gram39_run0Rows.map Grid.ofRows
private theorem box23791_14_gram39_run0_eq : (box23791_14_gram35_right.bind (run row23791Orientation.signs 32 0xa671a690a1607120a076a061a6902130a697a176a076908398639753a692a0726352a07180619231762071203210a29795869186928398639753635261526052853275327321532150212130732071203210)) = box23791_14_gram39_run0 := by decide +kernel

private def box23791_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram39_run0.bind (run row23791Orientation.signs 9 0xa671a690a1607120a076a061a6902130a697))).map Grid.toRows)
private def box23791_14_gram39_run32 : Option (Grid 12) := box23791_14_gram39_run32Rows.map Grid.ofRows
private theorem box23791_14_gram39_run32_eq : (box23791_14_gram39_run0.bind (run row23791Orientation.signs 9 0xa671a690a1607120a076a061a6902130a697)) = box23791_14_gram39_run32 := by decide +kernel

private theorem box23791_14_gram39_run : box23791_14_gram35_right.bind (run row23791Orientation.signs 41 0xa671a690a1607120a076a061a6902130a697a176a076908398639753a692a0726352a07180619231762071203210a29795869186928398639753635261526052853275327321532150212130732071203210) = box23791_14_gram39_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xa671a690a1607120a076a061a6902130a697a176a076908398639753a692a0726352a07180619231762071203210a29795869186928398639753635261526052853275327321532150212130732071203210 box23791_14_gram39_run0_eq (box23791_14_gram39_run32_eq)

def box23791_14_gram39 : Tree 12 := .close 41 0xa671a690a1607120a076a061a6902130a697a176a076908398639753a692a0726352a07180619231762071203210a29795869186928398639753635261526052853275327321532150212130732071203210
private theorem box23791_14_gram39_checked : box23791_14_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram39_run (by decide +kernel)

def box23791_14_gram35 : Tree 12 := .split 0 0x0 1 2 (97816370442941) box23791_14_gram36 box23791_14_gram39
private theorem box23791_14_gram35_checked : box23791_14_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram35_run box23791_14_gram35_left_eq box23791_14_gram35_right_eq box23791_14_gram36_checked box23791_14_gram39_checked

def box23791_14_gram29 : Tree 12 := .split 2 0x74327320 0 7 (116624377629280) box23791_14_gram30 box23791_14_gram35
private theorem box23791_14_gram29_checked : box23791_14_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram29_run box23791_14_gram29_left_eq box23791_14_gram29_right_eq box23791_14_gram30_checked box23791_14_gram35_checked

def box23791_14_gram23 : Tree 12 := .split 24 0x438142515481826180617182813242818261635261526052813282615021213032102130321061528132803221303210 0 7 (106323831010668) box23791_14_gram24 box23791_14_gram29
theorem box23791_14_gram23_checked : box23791_14_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram23_run box23791_14_gram23_left_eq box23791_14_gram23_right_eq box23791_14_gram24_checked box23791_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
