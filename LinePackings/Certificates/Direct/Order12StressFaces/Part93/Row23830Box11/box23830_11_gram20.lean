module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram6_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_11_gram20_run0 : Option (Grid 12) := box23830_11_gram20_run0Rows.map Grid.ofRows
private theorem box23830_11_gram20_run0_eq : (box23830_11_gram6_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_11_gram20_run0 := by decide +kernel

private theorem box23830_11_gram20_run : box23830_11_gram6_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_11_gram20_run0 :=
  box23830_11_gram20_run0_eq

private def box23830_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram20_run0 0 0 1 11 (80576053334763) false).map Grid.toRows)
private def box23830_11_gram20_left : Option (Grid 12) := box23830_11_gram20_leftRows.map Grid.ofRows
private theorem box23830_11_gram20_left_eq : splitChild? row23830Orientation.signs box23830_11_gram20_run0 0 0 1 11 (80576053334763) false = box23830_11_gram20_left := by decide +kernel

private def box23830_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram20_run0 0 0 1 11 (80576053334763) true).map Grid.toRows)
private def box23830_11_gram20_right : Option (Grid 12) := box23830_11_gram20_rightRows.map Grid.ofRows
private theorem box23830_11_gram20_right_eq : splitChild? row23830Orientation.signs box23830_11_gram20_run0 0 0 1 11 (80576053334763) true = box23830_11_gram20_right := by decide +kernel

private def box23830_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram20_left.bind (run row23830Orientation.signs 6 0x7032324042534351405154b1))).map Grid.toRows)
private def box23830_11_gram21_run0 : Option (Grid 12) := box23830_11_gram21_run0Rows.map Grid.ofRows
private theorem box23830_11_gram21_run0_eq : (box23830_11_gram20_left.bind (run row23830Orientation.signs 6 0x7032324042534351405154b1)) = box23830_11_gram21_run0 := by decide +kernel

private theorem box23830_11_gram21_run : box23830_11_gram20_left.bind (run row23830Orientation.signs 6 0x7032324042534351405154b1) = box23830_11_gram21_run0 :=
  box23830_11_gram21_run0_eq

private def box23830_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram21_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram21_left : Option (Grid 12) := box23830_11_gram21_leftRows.map Grid.ofRows
private theorem box23830_11_gram21_left_eq : splitChild? row23830Orientation.signs box23830_11_gram21_run0 0 0 0 5 (197479361566427) false = box23830_11_gram21_left := by decide +kernel

private def box23830_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram21_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram21_right : Option (Grid 12) := box23830_11_gram21_rightRows.map Grid.ofRows
private theorem box23830_11_gram21_right_eq : splitChild? row23830Orientation.signs box23830_11_gram21_run0 0 0 0 5 (197479361566427) true = box23830_11_gram21_right := by decide +kernel

private def box23830_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram21_left.bind (run row23830Orientation.signs 31 0x703264903240738576a4425390437532743294b064b0904394b0b69064903240742086b973854253904394b0b6903240712090434351b051405121505310))).map Grid.toRows)
private def box23830_11_gram22_run0 : Option (Grid 12) := box23830_11_gram22_run0Rows.map Grid.ofRows
private theorem box23830_11_gram22_run0_eq : (box23830_11_gram21_left.bind (run row23830Orientation.signs 31 0x703264903240738576a4425390437532743294b064b0904394b0b69064903240742086b973854253904394b0b6903240712090434351b051405121505310)) = box23830_11_gram22_run0 := by decide +kernel

private theorem box23830_11_gram22_run : box23830_11_gram21_left.bind (run row23830Orientation.signs 31 0x703264903240738576a4425390437532743294b064b0904394b0b69064903240742086b973854253904394b0b6903240712090434351b051405121505310) = box23830_11_gram22_run0 :=
  box23830_11_gram22_run0_eq

private def box23830_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram22_run0 0 0 1 11 (75068045041796) false).map Grid.toRows)
private def box23830_11_gram22_left : Option (Grid 12) := box23830_11_gram22_leftRows.map Grid.ofRows
private theorem box23830_11_gram22_left_eq : splitChild? row23830Orientation.signs box23830_11_gram22_run0 0 0 1 11 (75068045041796) false = box23830_11_gram22_left := by decide +kernel

private def box23830_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram22_run0 0 0 1 11 (75068045041796) true).map Grid.toRows)
private def box23830_11_gram22_right : Option (Grid 12) := box23830_11_gram22_rightRows.map Grid.ofRows
private theorem box23830_11_gram22_right_eq : splitChild? row23830Orientation.signs box23830_11_gram22_run0 0 0 1 11 (75068045041796) true = box23830_11_gram22_right := by decide +kernel

private def box23830_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram22_left.bind (run row23830Orientation.signs 23 0x76a4764264b0b690742064a774a676a44253904360727642743270324351405164b0b69032407420425354b1b051))).map Grid.toRows)
private def box23830_11_gram23_run0 : Option (Grid 12) := box23830_11_gram23_run0Rows.map Grid.ofRows
private theorem box23830_11_gram23_run0_eq : (box23830_11_gram22_left.bind (run row23830Orientation.signs 23 0x76a4764264b0b690742064a774a676a44253904360727642743270324351405164b0b69032407420425354b1b051)) = box23830_11_gram23_run0 := by decide +kernel

private theorem box23830_11_gram23_run : box23830_11_gram22_left.bind (run row23830Orientation.signs 23 0x76a4764264b0b690742064a774a676a44253904360727642743270324351405164b0b69032407420425354b1b051) = box23830_11_gram23_run0 :=
  box23830_11_gram23_run0_eq

def box23830_11_gram23 : Tree 12 := .close 23 0x76a4764264b0b690742064a774a676a44253904360727642743270324351405164b0b69032407420425354b1b051
private theorem box23830_11_gram23_checked : box23830_11_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram23_run (by decide +kernel)

private def box23830_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram22_right.bind (run row23830Orientation.signs 32 0x817661b5867576a47164657286b164b0b690742064a774a676a47094425390438672617297627642713294b064b0b69092403240742064a774a676a482534253904376427432703265b143514051972194b064b091b061b0b690924032407420425354b1b051))).map Grid.toRows)
private def box23830_11_gram24_run0 : Option (Grid 12) := box23830_11_gram24_run0Rows.map Grid.ofRows
private theorem box23830_11_gram24_run0_eq : (box23830_11_gram22_right.bind (run row23830Orientation.signs 32 0x817661b5867576a47164657286b164b0b690742064a774a676a47094425390438672617297627642713294b064b0b69092403240742064a774a676a482534253904376427432703265b143514051972194b064b091b061b0b690924032407420425354b1b051)) = box23830_11_gram24_run0 := by decide +kernel

private def box23830_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram24_run0.bind (run row23830Orientation.signs 19 0x817661b5867576a47164657286b164b0b690742064a774a676a4709442539043867261729762))).map Grid.toRows)
private def box23830_11_gram24_run32 : Option (Grid 12) := box23830_11_gram24_run32Rows.map Grid.ofRows
private theorem box23830_11_gram24_run32_eq : (box23830_11_gram24_run0.bind (run row23830Orientation.signs 19 0x817661b5867576a47164657286b164b0b690742064a774a676a4709442539043867261729762)) = box23830_11_gram24_run32 := by decide +kernel

private theorem box23830_11_gram24_run : box23830_11_gram22_right.bind (run row23830Orientation.signs 51 0x817661b5867576a47164657286b164b0b690742064a774a676a47094425390438672617297627642713294b064b0b69092403240742064a774a676a482534253904376427432703265b143514051972194b064b091b061b0b690924032407420425354b1b051) = box23830_11_gram24_run32 :=
  run_from_eq row23830Orientation.signs 32 19 0x817661b5867576a47164657286b164b0b690742064a774a676a47094425390438672617297627642713294b064b0b69092403240742064a774a676a482534253904376427432703265b143514051972194b064b091b061b0b690924032407420425354b1b051 box23830_11_gram24_run0_eq (box23830_11_gram24_run32_eq)

def box23830_11_gram24 : Tree 12 := .close 51 0x817661b5867576a47164657286b164b0b690742064a774a676a47094425390438672617297627642713294b064b0b69092403240742064a774a676a482534253904376427432703265b143514051972194b064b091b061b0b690924032407420425354b1b051
private theorem box23830_11_gram24_checked : box23830_11_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram24_run (by decide +kernel)

def box23830_11_gram22 : Tree 12 := .split 31 0x703264903240738576a4425390437532743294b064b0904394b0b69064903240742086b973854253904394b0b6903240712090434351b051405121505310 1 11 (75068045041796) box23830_11_gram23 box23830_11_gram24
private theorem box23830_11_gram22_checked : box23830_11_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram22_run box23830_11_gram22_left_eq box23830_11_gram22_right_eq box23830_11_gram23_checked box23830_11_gram24_checked

private def box23830_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram21_right.bind (run row23830Orientation.signs 27 0x76a49043753284327432703294b064b0b690649032407420738542539043703294b0324082534253805390434351b051405121505310))).map Grid.toRows)
private def box23830_11_gram25_run0 : Option (Grid 12) := box23830_11_gram25_run0Rows.map Grid.ofRows
private theorem box23830_11_gram25_run0_eq : (box23830_11_gram21_right.bind (run row23830Orientation.signs 27 0x76a49043753284327432703294b064b0b690649032407420738542539043703294b0324082534253805390434351b051405121505310)) = box23830_11_gram25_run0 := by decide +kernel

private theorem box23830_11_gram25_run : box23830_11_gram21_right.bind (run row23830Orientation.signs 27 0x76a49043753284327432703294b064b0b690649032407420738542539043703294b0324082534253805390434351b051405121505310) = box23830_11_gram25_run0 :=
  box23830_11_gram25_run0_eq

private def box23830_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram25_run0 0 0 1 11 (75068045041796) false).map Grid.toRows)
private def box23830_11_gram25_left : Option (Grid 12) := box23830_11_gram25_leftRows.map Grid.ofRows
private theorem box23830_11_gram25_left_eq : splitChild? row23830Orientation.signs box23830_11_gram25_run0 0 0 1 11 (75068045041796) false = box23830_11_gram25_left := by decide +kernel

private def box23830_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram25_run0 0 0 1 11 (75068045041796) true).map Grid.toRows)
private def box23830_11_gram25_right : Option (Grid 12) := box23830_11_gram25_rightRows.map Grid.ofRows
private theorem box23830_11_gram25_right_eq : splitChild? row23830Orientation.signs box23830_11_gram25_run0 0 0 1 11 (75068045041796) true = box23830_11_gram25_right := by decide +kernel

private def box23830_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram25_left.bind (run row23830Orientation.signs 30 0x64a774a676a4764264b0b690742064a774a676a44253904360727642743270324351405194b064b0b69064903240742073854253904354b140b1b051))).map Grid.toRows)
private def box23830_11_gram26_run0 : Option (Grid 12) := box23830_11_gram26_run0Rows.map Grid.ofRows
private theorem box23830_11_gram26_run0_eq : (box23830_11_gram25_left.bind (run row23830Orientation.signs 30 0x64a774a676a4764264b0b690742064a774a676a44253904360727642743270324351405194b064b0b69064903240742073854253904354b140b1b051)) = box23830_11_gram26_run0 := by decide +kernel

private theorem box23830_11_gram26_run : box23830_11_gram25_left.bind (run row23830Orientation.signs 30 0x64a774a676a4764264b0b690742064a774a676a44253904360727642743270324351405194b064b0b69064903240742073854253904354b140b1b051) = box23830_11_gram26_run0 :=
  box23830_11_gram26_run0_eq

def box23830_11_gram26 : Tree 12 := .close 30 0x64a774a676a4764264b0b690742064a774a676a44253904360727642743270324351405194b064b0b69064903240742073854253904354b140b1b051
private theorem box23830_11_gram26_checked : box23830_11_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram26_run (by decide +kernel)

private def box23830_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram25_right.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0b690649032407420712086b974a6738576a498b342532153924390437642753274324351405194b064b0b69032407420b3107385425385b184b154b1b351b051))).map Grid.toRows)
private def box23830_11_gram27_run0 : Option (Grid 12) := box23830_11_gram27_run0Rows.map Grid.ofRows
private theorem box23830_11_gram27_run0_eq : (box23830_11_gram25_right.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0b690649032407420712086b974a6738576a498b342532153924390437642753274324351405194b064b0b69032407420b3107385425385b184b154b1b351b051)) = box23830_11_gram27_run0 := by decide +kernel

private def box23830_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram27_run0.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0))).map Grid.toRows)
private def box23830_11_gram27_run32 : Option (Grid 12) := box23830_11_gram27_run32Rows.map Grid.ofRows
private theorem box23830_11_gram27_run32_eq : (box23830_11_gram27_run0.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0)) = box23830_11_gram27_run32 := by decide +kernel

private def box23830_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram27_run32.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a47094425392439043))).map Grid.toRows)
private def box23830_11_gram27_run64 : Option (Grid 12) := box23830_11_gram27_run64Rows.map Grid.ofRows
private theorem box23830_11_gram27_run64_eq : (box23830_11_gram27_run32.bind (run row23830Orientation.signs 32 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a47094425392439043)) = box23830_11_gram27_run64 := by decide +kernel

private def box23830_11_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram27_run64.bind (run row23830Orientation.signs 28 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685))).map Grid.toRows)
private def box23830_11_gram27_run96 : Option (Grid 12) := box23830_11_gram27_run96Rows.map Grid.ofRows
private theorem box23830_11_gram27_run96_eq : (box23830_11_gram27_run64.bind (run row23830Orientation.signs 28 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685)) = box23830_11_gram27_run96 := by decide +kernel

private theorem box23830_11_gram27_run : box23830_11_gram25_right.bind (run row23830Orientation.signs 124 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0b690649032407420712086b974a6738576a498b342532153924390437642753274324351405194b064b0b69032407420b3107385425385b184b154b1b351b051) = box23830_11_gram27_run96 :=
  run_from_eq row23830Orientation.signs 32 92 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0b690649032407420712086b974a6738576a498b342532153924390437642753274324351405194b064b0b69032407420b3107385425385b184b154b1b351b051 box23830_11_gram27_run0_eq (run_from_eq row23830Orientation.signs 32 60 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0 box23830_11_gram27_run32_eq (run_from_eq row23830Orientation.signs 32 28 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a47094425392439043 box23830_11_gram27_run64_eq (box23830_11_gram27_run96_eq)))

def box23830_11_gram27 : Tree 12 := .close 124 0x80a7a08780b670a67685a8758675a8b4a5b476a4a0946572a07260727562765286b165b161b0b6906490ba60a96064a774a6a27661b57685867576a4a0947094ba74a96490436572a072607297627562764286b165b194b061b0b6906490742097b864a774a6a296a27661b5b76576a470944253924390436572b76297627642b690649064a774a6978576a47642753294b06490924032407420951074a676a44253954392439043764265b1b251972194b064b091b061b0b690649032407420712086b974a6738576a498b342532153924390437642753274324351405194b064b0b69032407420b3107385425385b184b154b1b351b051
private theorem box23830_11_gram27_checked : box23830_11_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram27_run (by decide +kernel)

def box23830_11_gram25 : Tree 12 := .split 27 0x76a49043753284327432703294b064b0b690649032407420738542539043703294b0324082534253805390434351b051405121505310 1 11 (75068045041796) box23830_11_gram26 box23830_11_gram27
private theorem box23830_11_gram25_checked : box23830_11_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram25_run box23830_11_gram25_left_eq box23830_11_gram25_right_eq box23830_11_gram26_checked box23830_11_gram27_checked

def box23830_11_gram21 : Tree 12 := .split 6 0x7032324042534351405154b1 0 5 (197479361566427) box23830_11_gram22 box23830_11_gram25
private theorem box23830_11_gram21_checked : box23830_11_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram21_run box23830_11_gram21_left_eq box23830_11_gram21_right_eq box23830_11_gram22_checked box23830_11_gram25_checked

private def box23830_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram20_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_11_gram28_run0 : Option (Grid 12) := box23830_11_gram28_run0Rows.map Grid.ofRows
private theorem box23830_11_gram28_run0_eq : (box23830_11_gram20_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_11_gram28_run0 := by decide +kernel

private theorem box23830_11_gram28_run : box23830_11_gram20_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_11_gram28_run0 :=
  box23830_11_gram28_run0_eq

private def box23830_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram28_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram28_left : Option (Grid 12) := box23830_11_gram28_leftRows.map Grid.ofRows
private theorem box23830_11_gram28_left_eq : splitChild? row23830Orientation.signs box23830_11_gram28_run0 0 0 0 5 (197479361566427) false = box23830_11_gram28_left := by decide +kernel

private def box23830_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram28_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram28_right : Option (Grid 12) := box23830_11_gram28_rightRows.map Grid.ofRows
private theorem box23830_11_gram28_right_eq : splitChild? row23830Orientation.signs box23830_11_gram28_run0 0 0 0 5 (197479361566427) true = box23830_11_gram28_right := by decide +kernel

private def box23830_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram28_left.bind (run row23830Orientation.signs 14 0x904386b994b0b69032404253904394b0843080b14351b05140515310))).map Grid.toRows)
private def box23830_11_gram29_run0 : Option (Grid 12) := box23830_11_gram29_run0Rows.map Grid.ofRows
private theorem box23830_11_gram29_run0_eq : (box23830_11_gram28_left.bind (run row23830Orientation.signs 14 0x904386b994b0b69032404253904394b0843080b14351b05140515310)) = box23830_11_gram29_run0 := by decide +kernel

private theorem box23830_11_gram29_run : box23830_11_gram28_left.bind (run row23830Orientation.signs 14 0x904386b994b0b69032404253904394b0843080b14351b05140515310) = box23830_11_gram29_run0 :=
  box23830_11_gram29_run0_eq

private def box23830_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram29_run0 0 0 1 11 (86084061627729) false).map Grid.toRows)
private def box23830_11_gram29_left : Option (Grid 12) := box23830_11_gram29_leftRows.map Grid.ofRows
private theorem box23830_11_gram29_left_eq : splitChild? row23830Orientation.signs box23830_11_gram29_run0 0 0 1 11 (86084061627729) false = box23830_11_gram29_left := by decide +kernel

private def box23830_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram29_run0 0 0 1 11 (86084061627729) true).map Grid.toRows)
private def box23830_11_gram29_right : Option (Grid 12) := box23830_11_gram29_rightRows.map Grid.ofRows
private theorem box23830_11_gram29_right_eq : splitChild? row23830Orientation.signs box23830_11_gram29_run0 0 0 1 11 (86084061627729) true = box23830_11_gram29_right := by decide +kernel

private def box23830_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram29_left.bind (run row23830Orientation.signs 32 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b164b061b0b690b2409240742064a774a676a48253425390437642743294b064b0b69064903240742073854253904370324351405194b03240425384b154b1b051))).map Grid.toRows)
private def box23830_11_gram30_run0 : Option (Grid 12) := box23830_11_gram30_run0Rows.map Grid.ofRows
private theorem box23830_11_gram30_run0_eq : (box23830_11_gram29_left.bind (run row23830Orientation.signs 32 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b164b061b0b690b2409240742064a774a676a48253425390437642743294b064b0b69064903240742073854253904370324351405194b03240425384b154b1b051)) = box23830_11_gram30_run0 := by decide +kernel

private def box23830_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram30_run0.bind (run row23830Orientation.signs 18 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b1))).map Grid.toRows)
private def box23830_11_gram30_run32 : Option (Grid 12) := box23830_11_gram30_run32Rows.map Grid.ofRows
private theorem box23830_11_gram30_run32_eq : (box23830_11_gram30_run0.bind (run row23830Orientation.signs 18 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b1)) = box23830_11_gram30_run32 := by decide +kernel

private theorem box23830_11_gram30_run : box23830_11_gram29_left.bind (run row23830Orientation.signs 50 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b164b061b0b690b2409240742064a774a676a48253425390437642743294b064b0b69064903240742073854253904370324351405194b03240425384b154b1b051) = box23830_11_gram30_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b164b061b0b690b2409240742064a774a676a48253425390437642743294b064b0b69064903240742073854253904370324351405194b03240425384b154b1b051 box23830_11_gram30_run0_eq (box23830_11_gram30_run32_eq)

def box23830_11_gram30 : Tree 12 := .close 50 0x60b7608770b6b7868076867580b476a4709486726572b762976297427642843286b165b164b061b0b690b2409240742064a774a676a48253425390437642743294b064b0b69064903240742073854253904370324351405194b03240425384b154b1b051
private theorem box23830_11_gram30_checked : box23830_11_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram30_run (by decide +kernel)

private def box23830_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram29_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b0b69064a774a6a296a27676a464a774a676a49043764294b064b0b6906490924074204253904370324351405194b032407385425354b1b051))).map Grid.toRows)
private def box23830_11_gram31_run0 : Option (Grid 12) := box23830_11_gram31_run0Rows.map Grid.ofRows
private theorem box23830_11_gram31_run0_eq : (box23830_11_gram29_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b0b69064a774a6a296a27676a464a774a676a49043764294b064b0b6906490924074204253904370324351405194b032407385425354b1b051)) = box23830_11_gram31_run0 := by decide +kernel

private theorem box23830_11_gram31_run : box23830_11_gram29_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b0b69064a774a6a296a27676a464a774a676a49043764294b064b0b6906490924074204253904370324351405194b032407385425354b1b051) = box23830_11_gram31_run0 :=
  box23830_11_gram31_run0_eq

def box23830_11_gram31 : Tree 12 := .close 32 0xa094a964a07264b0b69064a774a6a296a27676a464a774a676a49043764294b064b0b6906490924074204253904370324351405194b032407385425354b1b051
private theorem box23830_11_gram31_checked : box23830_11_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram31_run (by decide +kernel)

def box23830_11_gram29 : Tree 12 := .split 14 0x904386b994b0b69032404253904394b0843080b14351b05140515310 1 11 (86084061627729) box23830_11_gram30 box23830_11_gram31
private theorem box23830_11_gram29_checked : box23830_11_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram29_run box23830_11_gram29_left_eq box23830_11_gram29_right_eq box23830_11_gram30_checked box23830_11_gram31_checked

private def box23830_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram28_right.bind (run row23830Orientation.signs 12 0x904394b03240904394b04253805390434351b05140515310))).map Grid.toRows)
private def box23830_11_gram32_run0 : Option (Grid 12) := box23830_11_gram32_run0Rows.map Grid.ofRows
private theorem box23830_11_gram32_run0_eq : (box23830_11_gram28_right.bind (run row23830Orientation.signs 12 0x904394b03240904394b04253805390434351b05140515310)) = box23830_11_gram32_run0 := by decide +kernel

private theorem box23830_11_gram32_run : box23830_11_gram28_right.bind (run row23830Orientation.signs 12 0x904394b03240904394b04253805390434351b05140515310) = box23830_11_gram32_run0 :=
  box23830_11_gram32_run0_eq

private def box23830_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram32_run0 0 0 1 11 (86084061627729) false).map Grid.toRows)
private def box23830_11_gram32_left : Option (Grid 12) := box23830_11_gram32_leftRows.map Grid.ofRows
private theorem box23830_11_gram32_left_eq : splitChild? row23830Orientation.signs box23830_11_gram32_run0 0 0 1 11 (86084061627729) false = box23830_11_gram32_left := by decide +kernel

private def box23830_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram32_run0 0 0 1 11 (86084061627729) true).map Grid.toRows)
private def box23830_11_gram32_right : Option (Grid 12) := box23830_11_gram32_rightRows.map Grid.ofRows
private theorem box23830_11_gram32_right_eq : splitChild? row23830Orientation.signs box23830_11_gram32_run0 0 0 1 11 (86084061627729) true = box23830_11_gram32_right := by decide +kernel

private def box23830_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram32_left.bind (run row23830Orientation.signs 32 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b69064903240742086b974a676a4ba9482534253904376427432654194b064b061b0b6906490324074204253904370324351405194b032407385425385b154b1b051))).map Grid.toRows)
private def box23830_11_gram33_run0 : Option (Grid 12) := box23830_11_gram33_run0Rows.map Grid.ofRows
private theorem box23830_11_gram33_run0_eq : (box23830_11_gram32_left.bind (run row23830Orientation.signs 32 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b69064903240742086b974a676a4ba9482534253904376427432654194b064b061b0b6906490324074204253904370324351405194b032407385425385b154b1b051)) = box23830_11_gram33_run0 := by decide +kernel

private def box23830_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram33_run0.bind (run row23830Orientation.signs 32 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b690))).map Grid.toRows)
private def box23830_11_gram33_run32 : Option (Grid 12) := box23830_11_gram33_run32Rows.map Grid.ofRows
private theorem box23830_11_gram33_run32_eq : (box23830_11_gram33_run0.bind (run row23830Orientation.signs 32 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b690)) = box23830_11_gram33_run32 := by decide +kernel

private def box23830_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram33_run32.bind (run row23830Orientation.signs 2 0xa096a086))).map Grid.toRows)
private def box23830_11_gram33_run64 : Option (Grid 12) := box23830_11_gram33_run64Rows.map Grid.ofRows
private theorem box23830_11_gram33_run64_eq : (box23830_11_gram33_run32.bind (run row23830Orientation.signs 2 0xa096a086)) = box23830_11_gram33_run64 := by decide +kernel

private theorem box23830_11_gram33_run : box23830_11_gram32_left.bind (run row23830Orientation.signs 66 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b69064903240742086b974a676a4ba9482534253904376427432654194b064b061b0b6906490324074204253904370324351405194b032407385425385b154b1b051) = box23830_11_gram33_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b69064903240742086b974a676a4ba9482534253904376427432654194b064b061b0b6906490324074204253904370324351405194b032407385425385b154b1b051 box23830_11_gram33_run0_eq (run_from_eq row23830Orientation.signs 32 2 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b690 box23830_11_gram33_run32_eq (box23830_11_gram33_run64_eq))

def box23830_11_gram33 : Tree 12 := .close 66 0xa096a086a8758675a5b460a4a094a07286b1b690ba60a960ba40a940a27661b576a4a094a9646572a072649064a774a6a296a27676a4924390438672764294b064b0b69064903240742086b974a676a4ba9482534253904376427432654194b064b061b0b6906490324074204253904370324351405194b032407385425385b154b1b051
private theorem box23830_11_gram33_checked : box23830_11_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram33_run (by decide +kernel)

private def box23830_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram32_right.bind (run row23830Orientation.signs 32 0xa094a964a07264a06490a27676a460a4a094a964a07264a774a6a296a27676a4764294b064b0b6909240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b03240738554b140b1b051))).map Grid.toRows)
private def box23830_11_gram34_run0 : Option (Grid 12) := box23830_11_gram34_run0Rows.map Grid.ofRows
private theorem box23830_11_gram34_run0_eq : (box23830_11_gram32_right.bind (run row23830Orientation.signs 32 0xa094a964a07264a06490a27676a460a4a094a964a07264a774a6a296a27676a4764294b064b0b6909240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b03240738554b140b1b051)) = box23830_11_gram34_run0 := by decide +kernel

private def box23830_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram34_run0.bind (run row23830Orientation.signs 12 0xa094a964a07264a06490a27676a460a4a094a964a07264a7))).map Grid.toRows)
private def box23830_11_gram34_run32 : Option (Grid 12) := box23830_11_gram34_run32Rows.map Grid.ofRows
private theorem box23830_11_gram34_run32_eq : (box23830_11_gram34_run0.bind (run row23830Orientation.signs 12 0xa094a964a07264a06490a27676a460a4a094a964a07264a7)) = box23830_11_gram34_run32 := by decide +kernel

private theorem box23830_11_gram34_run : box23830_11_gram32_right.bind (run row23830Orientation.signs 44 0xa094a964a07264a06490a27676a460a4a094a964a07264a774a6a296a27676a4764294b064b0b6909240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b03240738554b140b1b051) = box23830_11_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0xa094a964a07264a06490a27676a460a4a094a964a07264a774a6a296a27676a4764294b064b0b6909240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b03240738554b140b1b051 box23830_11_gram34_run0_eq (box23830_11_gram34_run32_eq)

def box23830_11_gram34 : Tree 12 := .close 44 0xa094a964a07264a06490a27676a460a4a094a964a07264a774a6a296a27676a4764294b064b0b6909240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b03240738554b140b1b051
private theorem box23830_11_gram34_checked : box23830_11_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram34_run (by decide +kernel)

def box23830_11_gram32 : Tree 12 := .split 12 0x904394b03240904394b04253805390434351b05140515310 1 11 (86084061627729) box23830_11_gram33 box23830_11_gram34
private theorem box23830_11_gram32_checked : box23830_11_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram32_run box23830_11_gram32_left_eq box23830_11_gram32_right_eq box23830_11_gram33_checked box23830_11_gram34_checked

def box23830_11_gram28 : Tree 12 := .split 1 0x54b1 0 5 (197479361566427) box23830_11_gram29 box23830_11_gram32
private theorem box23830_11_gram28_checked : box23830_11_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram28_run box23830_11_gram28_left_eq box23830_11_gram28_right_eq box23830_11_gram29_checked box23830_11_gram32_checked

def box23830_11_gram20 : Tree 12 := .split 1 0x5310 1 11 (80576053334763) box23830_11_gram21 box23830_11_gram28
theorem box23830_11_gram20_checked : box23830_11_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram20_run box23830_11_gram20_left_eq box23830_11_gram20_right_eq box23830_11_gram21_checked box23830_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
