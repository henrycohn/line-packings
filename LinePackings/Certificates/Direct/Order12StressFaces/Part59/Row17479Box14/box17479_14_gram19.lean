module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box17479_14_gram19_run0 : Option (Grid 12) := box17479_14_gram19_run0Rows.map Grid.ofRows
private theorem box17479_14_gram19_run0_eq : (box17479_14_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051)) = box17479_14_gram19_run0 := by decide +kernel

private theorem box17479_14_gram19_run : box17479_14_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051) = box17479_14_gram19_run0 :=
  box17479_14_gram19_run0_eq

private def box17479_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram19_run0 0 0 1 5 (76870494558632) false).map Grid.toRows)
private def box17479_14_gram19_left : Option (Grid 12) := box17479_14_gram19_leftRows.map Grid.ofRows
private theorem box17479_14_gram19_left_eq : splitChild? row17479Orientation.signs box17479_14_gram19_run0 0 0 1 5 (76870494558632) false = box17479_14_gram19_left := by decide +kernel

private def box17479_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram19_run0 0 0 1 5 (76870494558632) true).map Grid.toRows)
private def box17479_14_gram19_right : Option (Grid 12) := box17479_14_gram19_rightRows.map Grid.ofRows
private theorem box17479_14_gram19_right_eq : splitChild? row17479Orientation.signs box17479_14_gram19_run0 0 0 1 5 (76870494558632) true = box17479_14_gram19_right := by decide +kernel

private def box17479_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram19_left.bind (run row17479Orientation.signs 5 0x40314310405140314310))).map Grid.toRows)
private def box17479_14_gram20_run0 : Option (Grid 12) := box17479_14_gram20_run0Rows.map Grid.ofRows
private theorem box17479_14_gram20_run0_eq : (box17479_14_gram19_left.bind (run row17479Orientation.signs 5 0x40314310405140314310)) = box17479_14_gram20_run0 := by decide +kernel

private theorem box17479_14_gram20_run : box17479_14_gram19_left.bind (run row17479Orientation.signs 5 0x40314310405140314310) = box17479_14_gram20_run0 :=
  box17479_14_gram20_run0_eq

def box17479_14_gram20 : Tree 12 := .close 5 0x40314310405140314310
private theorem box17479_14_gram20_checked : box17479_14_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram20_run (by decide +kernel)

private def box17479_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram19_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310403143104051))).map Grid.toRows)
private def box17479_14_gram21_run0 : Option (Grid 12) := box17479_14_gram21_run0Rows.map Grid.ofRows
private theorem box17479_14_gram21_run0_eq : (box17479_14_gram19_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310403143104051)) = box17479_14_gram21_run0 := by decide +kernel

private theorem box17479_14_gram21_run : box17479_14_gram19_right.bind (run row17479Orientation.signs 9 0x605250414031431040314310403143104051) = box17479_14_gram21_run0 :=
  box17479_14_gram21_run0_eq

private def box17479_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram21_run0 0 0 0 5 (150196542575161) false).map Grid.toRows)
private def box17479_14_gram21_left : Option (Grid 12) := box17479_14_gram21_leftRows.map Grid.ofRows
private theorem box17479_14_gram21_left_eq : splitChild? row17479Orientation.signs box17479_14_gram21_run0 0 0 0 5 (150196542575161) false = box17479_14_gram21_left := by decide +kernel

private def box17479_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram21_run0 0 0 0 5 (150196542575161) true).map Grid.toRows)
private def box17479_14_gram21_right : Option (Grid 12) := box17479_14_gram21_rightRows.map Grid.ofRows
private theorem box17479_14_gram21_right_eq : splitChild? row17479Orientation.signs box17479_14_gram21_run0 0 0 0 5 (150196542575161) true = box17479_14_gram21_right := by decide +kernel

private def box17479_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram21_left.bind (run row17479Orientation.signs 4 0x6152605294602150))).map Grid.toRows)
private def box17479_14_gram22_run0 : Option (Grid 12) := box17479_14_gram22_run0Rows.map Grid.ofRows
private theorem box17479_14_gram22_run0_eq : (box17479_14_gram21_left.bind (run row17479Orientation.signs 4 0x6152605294602150)) = box17479_14_gram22_run0 := by decide +kernel

private theorem box17479_14_gram22_run : box17479_14_gram21_left.bind (run row17479Orientation.signs 4 0x6152605294602150) = box17479_14_gram22_run0 :=
  box17479_14_gram22_run0_eq

private def box17479_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram22_run0 0 0 1 5 (98946982422611) false).map Grid.toRows)
private def box17479_14_gram22_left : Option (Grid 12) := box17479_14_gram22_leftRows.map Grid.ofRows
private theorem box17479_14_gram22_left_eq : splitChild? row17479Orientation.signs box17479_14_gram22_run0 0 0 1 5 (98946982422611) false = box17479_14_gram22_left := by decide +kernel

private def box17479_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram22_run0 0 0 1 5 (98946982422611) true).map Grid.toRows)
private def box17479_14_gram22_right : Option (Grid 12) := box17479_14_gram22_rightRows.map Grid.ofRows
private theorem box17479_14_gram22_right_eq : splitChild? row17479Orientation.signs box17479_14_gram22_run0 0 0 1 5 (98946982422611) true = box17479_14_gram22_right := by decide +kernel

private def box17479_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram22_left.bind (run row17479Orientation.signs 17 0x9065504195314031956091409430531043105041403194609540431091a4a1544051))).map Grid.toRows)
private def box17479_14_gram23_run0 : Option (Grid 12) := box17479_14_gram23_run0Rows.map Grid.ofRows
private theorem box17479_14_gram23_run0_eq : (box17479_14_gram22_left.bind (run row17479Orientation.signs 17 0x9065504195314031956091409430531043105041403194609540431091a4a1544051)) = box17479_14_gram23_run0 := by decide +kernel

private theorem box17479_14_gram23_run : box17479_14_gram22_left.bind (run row17479Orientation.signs 17 0x9065504195314031956091409430531043105041403194609540431091a4a1544051) = box17479_14_gram23_run0 :=
  box17479_14_gram23_run0_eq

def box17479_14_gram23 : Tree 12 := .close 17 0x9065504195314031956091409430531043105041403194609540431091a4a1544051
private theorem box17479_14_gram23_checked : box17479_14_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram23_run (by decide +kernel)

private def box17479_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram22_right.bind (run row17479Orientation.signs 10 0x956042509540403194604310b685b58186514051))).map Grid.toRows)
private def box17479_14_gram24_run0 : Option (Grid 12) := box17479_14_gram24_run0Rows.map Grid.ofRows
private theorem box17479_14_gram24_run0_eq : (box17479_14_gram22_right.bind (run row17479Orientation.signs 10 0x956042509540403194604310b685b58186514051)) = box17479_14_gram24_run0 := by decide +kernel

private theorem box17479_14_gram24_run : box17479_14_gram22_right.bind (run row17479Orientation.signs 10 0x956042509540403194604310b685b58186514051) = box17479_14_gram24_run0 :=
  box17479_14_gram24_run0_eq

private def box17479_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram24_run0 0 0 0 5 (133028478396849) false).map Grid.toRows)
private def box17479_14_gram24_left : Option (Grid 12) := box17479_14_gram24_leftRows.map Grid.ofRows
private theorem box17479_14_gram24_left_eq : splitChild? row17479Orientation.signs box17479_14_gram24_run0 0 0 0 5 (133028478396849) false = box17479_14_gram24_left := by decide +kernel

private def box17479_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram24_run0 0 0 0 5 (133028478396849) true).map Grid.toRows)
private def box17479_14_gram24_right : Option (Grid 12) := box17479_14_gram24_rightRows.map Grid.ofRows
private theorem box17479_14_gram24_right_eq : splitChild? row17479Orientation.signs box17479_14_gram24_run0 0 0 0 5 (133028478396849) true = box17479_14_gram24_right := by decide +kernel

private def box17479_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram24_left.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193ba42403143219560631061939053a243635295604250615032406310a39580656193425390536352615260524031432195604250915021506340324053104310))).map Grid.toRows)
private def box17479_14_gram25_run0 : Option (Grid 12) := box17479_14_gram25_run0Rows.map Grid.ofRows
private theorem box17479_14_gram25_run0_eq : (box17479_14_gram24_left.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193ba42403143219560631061939053a243635295604250615032406310a39580656193425390536352615260524031432195604250915021506340324053104310)) = box17479_14_gram25_run0 := by decide +kernel

private def box17479_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_run0.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193))).map Grid.toRows)
private def box17479_14_gram25_run32 : Option (Grid 12) := box17479_14_gram25_run32Rows.map Grid.ofRows
private theorem box17479_14_gram25_run32_eq : (box17479_14_gram25_run0.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193)) = box17479_14_gram25_run32 := by decide +kernel

private def box17479_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_run32.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a395216561939153))).map Grid.toRows)
private def box17479_14_gram25_run64 : Option (Grid 12) := box17479_14_gram25_run64Rows.map Grid.ofRows
private theorem box17479_14_gram25_run64_eq : (box17479_14_gram25_run32.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a395216561939153)) = box17479_14_gram25_run64 := by decide +kernel

private def box17479_14_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_run64.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450))).map Grid.toRows)
private def box17479_14_gram25_run96 : Option (Grid 12) := box17479_14_gram25_run96Rows.map Grid.ofRows
private theorem box17479_14_gram25_run96_eq : (box17479_14_gram25_run64.bind (run row17479Orientation.signs 32 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450)) = box17479_14_gram25_run96 := by decide +kernel

private def box17479_14_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_run96.bind (run row17479Orientation.signs 22 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b6815061406140519231432195605160))).map Grid.toRows)
private def box17479_14_gram25_run128 : Option (Grid 12) := box17479_14_gram25_run128Rows.map Grid.ofRows
private theorem box17479_14_gram25_run128_eq : (box17479_14_gram25_run96.bind (run row17479Orientation.signs 22 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b6815061406140519231432195605160)) = box17479_14_gram25_run128 := by decide +kernel

private theorem box17479_14_gram25_run : box17479_14_gram24_left.bind (run row17479Orientation.signs 150 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193ba42403143219560631061939053a243635295604250615032406310a39580656193425390536352615260524031432195604250915021506340324053104310) = box17479_14_gram25_run128 :=
  run_from_eq row17479Orientation.signs 32 118 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193ba42403143219560631061939053a243635295604250615032406310a39580656193425390536352615260524031432195604250915021506340324053104310 box17479_14_gram25_run0_eq (run_from_eq row17479Orientation.signs 32 86 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193 box17479_14_gram25_run32_eq (run_from_eq row17479Orientation.signs 32 54 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a395216561939153 box17479_14_gram25_run64_eq (run_from_eq row17479Orientation.signs 32 22 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450 box17479_14_gram25_run96_eq (box17479_14_gram25_run128_eq))))

private def box17479_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram25_run128 0 0 1 5 (113021619720116) false).map Grid.toRows)
private def box17479_14_gram25_left : Option (Grid 12) := box17479_14_gram25_leftRows.map Grid.ofRows
private theorem box17479_14_gram25_left_eq : splitChild? row17479Orientation.signs box17479_14_gram25_run128 0 0 1 5 (113021619720116) false = box17479_14_gram25_left := by decide +kernel

private def box17479_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram25_run128 0 0 1 5 (113021619720116) true).map Grid.toRows)
private def box17479_14_gram25_right : Option (Grid 12) := box17479_14_gram25_rightRows.map Grid.ofRows
private theorem box17479_14_gram25_right_eq : splitChild? row17479Orientation.signs box17479_14_gram25_run128 0 0 1 5 (113021619720116) true = box17479_14_gram25_right := by decide +kernel

private def box17479_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_left.bind (run row17479Orientation.signs 1 0x6051))).map Grid.toRows)
private def box17479_14_gram26_run0 : Option (Grid 12) := box17479_14_gram26_run0Rows.map Grid.ofRows
private theorem box17479_14_gram26_run0_eq : (box17479_14_gram25_left.bind (run row17479Orientation.signs 1 0x6051)) = box17479_14_gram26_run0 := by decide +kernel

private theorem box17479_14_gram26_run : box17479_14_gram25_left.bind (run row17479Orientation.signs 1 0x6051) = box17479_14_gram26_run0 :=
  box17479_14_gram26_run0_eq

def box17479_14_gram26 : Tree 12 := .close 1 0x6051
private theorem box17479_14_gram26_checked : box17479_14_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram26_run (by decide +kernel)

private def box17479_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram25_right.bind (run row17479Orientation.signs 17 0x312032b8b2a72165b3a4ba43a243b382b271ba6142514321a6904250215071203210))).map Grid.toRows)
private def box17479_14_gram27_run0 : Option (Grid 12) := box17479_14_gram27_run0Rows.map Grid.ofRows
private theorem box17479_14_gram27_run0_eq : (box17479_14_gram25_right.bind (run row17479Orientation.signs 17 0x312032b8b2a72165b3a4ba43a243b382b271ba6142514321a6904250215071203210)) = box17479_14_gram27_run0 := by decide +kernel

private theorem box17479_14_gram27_run : box17479_14_gram25_right.bind (run row17479Orientation.signs 17 0x312032b8b2a72165b3a4ba43a243b382b271ba6142514321a6904250215071203210) = box17479_14_gram27_run0 :=
  box17479_14_gram27_run0_eq

def box17479_14_gram27 : Tree 12 := .close 17 0x312032b8b2a72165b3a4ba43a243b382b271ba6142514321a6904250215071203210
private theorem box17479_14_gram27_checked : box17479_14_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram27_run (by decide +kernel)

def box17479_14_gram25 : Tree 12 := .split 150 0xa395a1957195a095a175a0752165b3a461934253a543759261526052b681506140614051923143219560516097506450425021507120631053103210b2a797a5a3957195a09570959265216561939053a5437592615260528132506140614051923143219560516097506450425063105310321097a5a395926582652165619391539053a543759261529231403143219560516097504250861063105310321097a571a5a3952165619391539053a543a1436152405140314321516042507150631053103210a39570959265216561939560516063106193905363106193631097a561936310619363106193ba42403143219560631061939053a243635295604250615032406310a39580656193425390536352615260524031432195604250915021506340324053104310 1 5 (113021619720116) box17479_14_gram26 box17479_14_gram27
private theorem box17479_14_gram25_checked : box17479_14_gram25.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram25_run box17479_14_gram25_left_eq box17479_14_gram25_right_eq box17479_14_gram26_checked box17479_14_gram27_checked

private def box17479_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram24_right.bind (run row17479Orientation.signs 13 0x9351539091509520926590529560926590536052956095305310))).map Grid.toRows)
private def box17479_14_gram28_run0 : Option (Grid 12) := box17479_14_gram28_run0Rows.map Grid.ofRows
private theorem box17479_14_gram28_run0_eq : (box17479_14_gram24_right.bind (run row17479Orientation.signs 13 0x9351539091509520926590529560926590536052956095305310)) = box17479_14_gram28_run0 := by decide +kernel

private theorem box17479_14_gram28_run : box17479_14_gram24_right.bind (run row17479Orientation.signs 13 0x9351539091509520926590529560926590536052956095305310) = box17479_14_gram28_run0 :=
  box17479_14_gram28_run0_eq

def box17479_14_gram28 : Tree 12 := .close 13 0x9351539091509520926590529560926590536052956095305310
private theorem box17479_14_gram28_checked : box17479_14_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram28_run (by decide +kernel)

def box17479_14_gram24 : Tree 12 := .split 10 0x956042509540403194604310b685b58186514051 0 5 (133028478396849) box17479_14_gram25 box17479_14_gram28
private theorem box17479_14_gram24_checked : box17479_14_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram24_run box17479_14_gram24_left_eq box17479_14_gram24_right_eq box17479_14_gram25_checked box17479_14_gram28_checked

def box17479_14_gram22 : Tree 12 := .split 4 0x6152605294602150 1 5 (98946982422611) box17479_14_gram23 box17479_14_gram24
private theorem box17479_14_gram22_checked : box17479_14_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram22_run box17479_14_gram22_left_eq box17479_14_gram22_right_eq box17479_14_gram23_checked box17479_14_gram24_checked

private def box17479_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram21_right.bind (run row17479Orientation.signs 19 0x9052504140319560954092409430431092654053954360525041403194604350425095305310))).map Grid.toRows)
private def box17479_14_gram29_run0 : Option (Grid 12) := box17479_14_gram29_run0Rows.map Grid.ofRows
private theorem box17479_14_gram29_run0_eq : (box17479_14_gram21_right.bind (run row17479Orientation.signs 19 0x9052504140319560954092409430431092654053954360525041403194604350425095305310)) = box17479_14_gram29_run0 := by decide +kernel

private theorem box17479_14_gram29_run : box17479_14_gram21_right.bind (run row17479Orientation.signs 19 0x9052504140319560954092409430431092654053954360525041403194604350425095305310) = box17479_14_gram29_run0 :=
  box17479_14_gram29_run0_eq

def box17479_14_gram29 : Tree 12 := .close 19 0x9052504140319560954092409430431092654053954360525041403194604350425095305310
private theorem box17479_14_gram29_checked : box17479_14_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram29_run (by decide +kernel)

def box17479_14_gram21 : Tree 12 := .split 9 0x605250414031431040314310403143104051 0 5 (150196542575161) box17479_14_gram22 box17479_14_gram29
private theorem box17479_14_gram21_checked : box17479_14_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram21_run box17479_14_gram21_left_eq box17479_14_gram21_right_eq box17479_14_gram22_checked box17479_14_gram29_checked

def box17479_14_gram19 : Tree 12 := .split 3 0x403143104051 1 5 (76870494558632) box17479_14_gram20 box17479_14_gram21
theorem box17479_14_gram19_checked : box17479_14_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_14_gram19_run box17479_14_gram19_left_eq box17479_14_gram19_right_eq box17479_14_gram20_checked box17479_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
