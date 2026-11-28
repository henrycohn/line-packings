module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram266_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_27_gram267_run0 : Option (Grid 12) := box19941_27_gram267_run0Rows.map Grid.ofRows
private theorem box19941_27_gram267_run0_eq : (box19941_27_gram266_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_27_gram267_run0 := by decide +kernel

private theorem box19941_27_gram267_run : box19941_27_gram266_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_27_gram267_run0 :=
  box19941_27_gram267_run0_eq

private def box19941_27_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram267_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram267_left : Option (Grid 12) := box19941_27_gram267_leftRows.map Grid.ofRows
private theorem box19941_27_gram267_left_eq : splitChild? row19941Orientation.signs box19941_27_gram267_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram267_left := by decide +kernel

private def box19941_27_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram267_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram267_right : Option (Grid 12) := box19941_27_gram267_rightRows.map Grid.ofRows
private theorem box19941_27_gram267_right_eq : splitChild? row19941Orientation.signs box19941_27_gram267_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram267_right := by decide +kernel

private def box19941_27_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram267_left.bind (run row19941Orientation.signs 12 0x6532657163206120605250b1b073708187b381b3a3b1b731))).map Grid.toRows)
private def box19941_27_gram268_run0 : Option (Grid 12) := box19941_27_gram268_run0Rows.map Grid.ofRows
private theorem box19941_27_gram268_run0_eq : (box19941_27_gram267_left.bind (run row19941Orientation.signs 12 0x6532657163206120605250b1b073708187b381b3a3b1b731)) = box19941_27_gram268_run0 := by decide +kernel

private theorem box19941_27_gram268_run : box19941_27_gram267_left.bind (run row19941Orientation.signs 12 0x6532657163206120605250b1b073708187b381b3a3b1b731) = box19941_27_gram268_run0 :=
  box19941_27_gram268_run0_eq

private def box19941_27_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram268_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram268_left : Option (Grid 12) := box19941_27_gram268_leftRows.map Grid.ofRows
private theorem box19941_27_gram268_left_eq : splitChild? row19941Orientation.signs box19941_27_gram268_run0 0 0 4 11 (62116941193960) false = box19941_27_gram268_left := by decide +kernel

private def box19941_27_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram268_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram268_right : Option (Grid 12) := box19941_27_gram268_rightRows.map Grid.ofRows
private theorem box19941_27_gram268_right_eq : splitChild? row19941Orientation.signs box19941_27_gram268_run0 0 0 4 11 (62116941193960) true = box19941_27_gram268_right := by decide +kernel

private def box19941_27_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram268_left.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_27_gram269_run0 : Option (Grid 12) := box19941_27_gram269_run0Rows.map Grid.ofRows
private theorem box19941_27_gram269_run0_eq : (box19941_27_gram268_left.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_27_gram269_run0 := by decide +kernel

private theorem box19941_27_gram269_run : box19941_27_gram268_left.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_27_gram269_run0 :=
  box19941_27_gram269_run0_eq

private def box19941_27_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram269_run0 0 0 1 11 (79060369421838) false).map Grid.toRows)
private def box19941_27_gram269_left : Option (Grid 12) := box19941_27_gram269_leftRows.map Grid.ofRows
private theorem box19941_27_gram269_left_eq : splitChild? row19941Orientation.signs box19941_27_gram269_run0 0 0 1 11 (79060369421838) false = box19941_27_gram269_left := by decide +kernel

private def box19941_27_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram269_run0 0 0 1 11 (79060369421838) true).map Grid.toRows)
private def box19941_27_gram269_right : Option (Grid 12) := box19941_27_gram269_rightRows.map Grid.ofRows
private theorem box19941_27_gram269_right_eq : splitChild? row19941Orientation.signs box19941_27_gram269_run0 0 0 1 11 (79060369421838) true = box19941_27_gram269_right := by decide +kernel

private def box19941_27_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram269_left.bind (run row19941Orientation.signs 32 0x10b5b064b65460526532b671635164b061b0b6a0b730a6306320a0b460b46052653250b140b1b671a051a341b0316320612071baa1b4b073b652605270b150b1b251b051b731))).map Grid.toRows)
private def box19941_27_gram270_run0 : Option (Grid 12) := box19941_27_gram270_run0Rows.map Grid.ofRows
private theorem box19941_27_gram270_run0_eq : (box19941_27_gram269_left.bind (run row19941Orientation.signs 32 0x10b5b064b65460526532b671635164b061b0b6a0b730a6306320a0b460b46052653250b140b1b671a051a341b0316320612071baa1b4b073b652605270b150b1b251b051b731)) = box19941_27_gram270_run0 := by decide +kernel

private def box19941_27_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram270_run0.bind (run row19941Orientation.signs 3 0x10b5b064b654))).map Grid.toRows)
private def box19941_27_gram270_run32 : Option (Grid 12) := box19941_27_gram270_run32Rows.map Grid.ofRows
private theorem box19941_27_gram270_run32_eq : (box19941_27_gram270_run0.bind (run row19941Orientation.signs 3 0x10b5b064b654)) = box19941_27_gram270_run32 := by decide +kernel

private theorem box19941_27_gram270_run : box19941_27_gram269_left.bind (run row19941Orientation.signs 35 0x10b5b064b65460526532b671635164b061b0b6a0b730a6306320a0b460b46052653250b140b1b671a051a341b0316320612071baa1b4b073b652605270b150b1b251b051b731) = box19941_27_gram270_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x10b5b064b65460526532b671635164b061b0b6a0b730a6306320a0b460b46052653250b140b1b671a051a341b0316320612071baa1b4b073b652605270b150b1b251b051b731 box19941_27_gram270_run0_eq (box19941_27_gram270_run32_eq)

def box19941_27_gram270 : Tree 12 := .close 35 0x10b5b064b65460526532b671635164b061b0b6a0b730a6306320a0b460b46052653250b140b1b671a051a341b0316320612071baa1b4b073b652605270b150b1b251b051b731
private theorem box19941_27_gram270_checked : box19941_27_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram269_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram270_run (by decide +kernel)

private def box19941_27_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram269_right.bind (run row19941Orientation.signs 22 0xb6a78173a65360526532a3b150b140b1a05184b06320a5b4a1b470b3b073605254b170b150b140b1b051b731))).map Grid.toRows)
private def box19941_27_gram271_run0 : Option (Grid 12) := box19941_27_gram271_run0Rows.map Grid.ofRows
private theorem box19941_27_gram271_run0_eq : (box19941_27_gram269_right.bind (run row19941Orientation.signs 22 0xb6a78173a65360526532a3b150b140b1a05184b06320a5b4a1b470b3b073605254b170b150b140b1b051b731)) = box19941_27_gram271_run0 := by decide +kernel

private theorem box19941_27_gram271_run : box19941_27_gram269_right.bind (run row19941Orientation.signs 22 0xb6a78173a65360526532a3b150b140b1a05184b06320a5b4a1b470b3b073605254b170b150b140b1b051b731) = box19941_27_gram271_run0 :=
  box19941_27_gram271_run0_eq

private def box19941_27_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram271_run0 0 0 3 11 (-112947225877597) false).map Grid.toRows)
private def box19941_27_gram271_left : Option (Grid 12) := box19941_27_gram271_leftRows.map Grid.ofRows
private theorem box19941_27_gram271_left_eq : splitChild? row19941Orientation.signs box19941_27_gram271_run0 0 0 3 11 (-112947225877597) false = box19941_27_gram271_left := by decide +kernel

private def box19941_27_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram271_run0 0 0 3 11 (-112947225877597) true).map Grid.toRows)
private def box19941_27_gram271_right : Option (Grid 12) := box19941_27_gram271_rightRows.map Grid.ofRows
private theorem box19941_27_gram271_right_eq : splitChild? row19941Orientation.signs box19941_27_gram271_run0 0 0 3 11 (-112947225877597) true = box19941_27_gram271_right := by decide +kernel

private def box19941_27_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram271_left.bind (run row19941Orientation.signs 32 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210b6a7907660b491848173807321536052653264b150b140b19781b6715341a6306320612043ba71bab6a760b4918487b381b370b3b073a3b1b671b73164b06120))).map Grid.toRows)
private def box19941_27_gram272_run0 : Option (Grid 12) := box19941_27_gram272_run0Rows.map Grid.ofRows
private theorem box19941_27_gram272_run0_eq : (box19941_27_gram271_left.bind (run row19941Orientation.signs 32 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210b6a7907660b491848173807321536052653264b150b140b19781b6715341a6306320612043ba71bab6a760b4918487b381b370b3b073a3b1b671b73164b06120)) = box19941_27_gram272_run0 := by decide +kernel

private def box19941_27_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram272_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210))).map Grid.toRows)
private def box19941_27_gram272_run32 : Option (Grid 12) := box19941_27_gram272_run32Rows.map Grid.ofRows
private theorem box19941_27_gram272_run32_eq : (box19941_27_gram272_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210)) = box19941_27_gram272_run32 := by decide +kernel

private def box19941_27_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram272_run32.bind (run row19941Orientation.signs 22 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694))).map Grid.toRows)
private def box19941_27_gram272_run64 : Option (Grid 12) := box19941_27_gram272_run64Rows.map Grid.ofRows
private theorem box19941_27_gram272_run64_eq : (box19941_27_gram272_run32.bind (run row19941Orientation.signs 22 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694)) = box19941_27_gram272_run64 := by decide +kernel

private theorem box19941_27_gram272_run : box19941_27_gram271_left.bind (run row19941Orientation.signs 86 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210b6a7907660b491848173807321536052653264b150b140b19781b6715341a6306320612043ba71bab6a760b4918487b381b370b3b073a3b1b671b73164b06120) = box19941_27_gram272_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210b6a7907660b491848173807321536052653264b150b140b19781b6715341a6306320612043ba71bab6a760b4918487b381b370b3b073a3b1b671b73164b06120 box19941_27_gram272_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210 box19941_27_gram272_run32_eq (box19941_27_gram272_run64_eq))

def box19941_27_gram272 : Tree 12 := .close 86 0x9130931093b891b491a4908490626052653263b192b18490b9806180b940a94021303210b265a9b460b48694215390626052653264b163b192b190b1b671b251b9806180b94021303210b26561b460b486949184215360526532b671a051904184b064b02130632061203210b6a7907660b491848173807321536052653264b150b140b19781b6715341a6306320612043ba71bab6a760b4918487b381b370b3b073a3b1b671b73164b06120
private theorem box19941_27_gram272_checked : box19941_27_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram272_run (by decide +kernel)

private def box19941_27_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram271_right.bind (run row19941Orientation.signs 28 0x806486b380b3b6536052b63184b064b063b061b0b6a06350a6306530652063205310a0b460b46052653250b140b1b671b03164b063206120))).map Grid.toRows)
private def box19941_27_gram273_run0 : Option (Grid 12) := box19941_27_gram273_run0Rows.map Grid.ofRows
private theorem box19941_27_gram273_run0_eq : (box19941_27_gram271_right.bind (run row19941Orientation.signs 28 0x806486b380b3b6536052b63184b064b063b061b0b6a06350a6306530652063205310a0b460b46052653250b140b1b671b03164b063206120)) = box19941_27_gram273_run0 := by decide +kernel

private theorem box19941_27_gram273_run : box19941_27_gram271_right.bind (run row19941Orientation.signs 28 0x806486b380b3b6536052b63184b064b063b061b0b6a06350a6306530652063205310a0b460b46052653250b140b1b671b03164b063206120) = box19941_27_gram273_run0 :=
  box19941_27_gram273_run0_eq

def box19941_27_gram273 : Tree 12 := .close 28 0x806486b380b3b6536052b63184b064b063b061b0b6a06350a6306530652063205310a0b460b46052653250b140b1b671b03164b063206120
private theorem box19941_27_gram273_checked : box19941_27_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram273_run (by decide +kernel)

def box19941_27_gram271 : Tree 12 := .split 22 0xb6a78173a65360526532a3b150b140b1a05184b06320a5b4a1b470b3b073605254b170b150b140b1b051b731 3 11 (-112947225877597) box19941_27_gram272 box19941_27_gram273
private theorem box19941_27_gram271_checked : box19941_27_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram269_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram271_run box19941_27_gram271_left_eq box19941_27_gram271_right_eq box19941_27_gram272_checked box19941_27_gram273_checked

def box19941_27_gram269 : Tree 12 := .split 2 0x435154b1 1 11 (79060369421838) box19941_27_gram270 box19941_27_gram271
private theorem box19941_27_gram269_checked : box19941_27_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram269_run box19941_27_gram269_left_eq box19941_27_gram269_right_eq box19941_27_gram270_checked box19941_27_gram271_checked

private def box19941_27_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram268_right.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4))).map Grid.toRows)
private def box19941_27_gram274_run0 : Option (Grid 12) := box19941_27_gram274_run0Rows.map Grid.ofRows
private theorem box19941_27_gram274_run0_eq : (box19941_27_gram268_right.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4)) = box19941_27_gram274_run0 := by decide +kernel

private theorem box19941_27_gram274_run : box19941_27_gram268_right.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4) = box19941_27_gram274_run0 :=
  box19941_27_gram274_run0_eq

private def box19941_27_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram274_run0 0 0 4 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram274_left : Option (Grid 12) := box19941_27_gram274_leftRows.map Grid.ofRows
private theorem box19941_27_gram274_left_eq : splitChild? row19941Orientation.signs box19941_27_gram274_run0 0 0 4 11 (67764750603253) false = box19941_27_gram274_left := by decide +kernel

private def box19941_27_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram274_run0 0 0 4 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram274_right : Option (Grid 12) := box19941_27_gram274_rightRows.map Grid.ofRows
private theorem box19941_27_gram274_right_eq : splitChild? row19941Orientation.signs box19941_27_gram274_run0 0 0 4 11 (67764750603253) true = box19941_27_gram274_right := by decide +kernel

private def box19941_27_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram274_left.bind (run row19941Orientation.signs 12 0xb6a7a653a253a3414351a251703143ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram275_run0 : Option (Grid 12) := box19941_27_gram275_run0Rows.map Grid.ofRows
private theorem box19941_27_gram275_run0_eq : (box19941_27_gram274_left.bind (run row19941Orientation.signs 12 0xb6a7a653a253a3414351a251703143ba71baa5b4a1b454b1)) = box19941_27_gram275_run0 := by decide +kernel

private theorem box19941_27_gram275_run : box19941_27_gram274_left.bind (run row19941Orientation.signs 12 0xb6a7a653a253a3414351a251703143ba71baa5b4a1b454b1) = box19941_27_gram275_run0 :=
  box19941_27_gram275_run0_eq

private def box19941_27_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram275_run0 0 0 1 11 (79060369421838) false).map Grid.toRows)
private def box19941_27_gram275_left : Option (Grid 12) := box19941_27_gram275_leftRows.map Grid.ofRows
private theorem box19941_27_gram275_left_eq : splitChild? row19941Orientation.signs box19941_27_gram275_run0 0 0 1 11 (79060369421838) false = box19941_27_gram275_left := by decide +kernel

private def box19941_27_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram275_run0 0 0 1 11 (79060369421838) true).map Grid.toRows)
private def box19941_27_gram275_right : Option (Grid 12) := box19941_27_gram275_rightRows.map Grid.ofRows
private theorem box19941_27_gram275_right_eq : splitChild? row19941Orientation.signs box19941_27_gram275_run0 0 0 1 11 (79060369421838) true = box19941_27_gram275_right := by decide +kernel

private def box19941_27_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram275_left.bind (run row19941Orientation.signs 24 0xb064b65460526532b6a1b67164b061b06370b730b6a7a1b461b460b46052a63264b154b150b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_27_gram276_run0 : Option (Grid 12) := box19941_27_gram276_run0Rows.map Grid.ofRows
private theorem box19941_27_gram276_run0_eq : (box19941_27_gram275_left.bind (run row19941Orientation.signs 24 0xb064b65460526532b6a1b67164b061b06370b730b6a7a1b461b460b46052a63264b154b150b140b1b671b051b731b031)) = box19941_27_gram276_run0 := by decide +kernel

private theorem box19941_27_gram276_run : box19941_27_gram275_left.bind (run row19941Orientation.signs 24 0xb064b65460526532b6a1b67164b061b06370b730b6a7a1b461b460b46052a63264b154b150b140b1b671b051b731b031) = box19941_27_gram276_run0 :=
  box19941_27_gram276_run0_eq

def box19941_27_gram276 : Tree 12 := .close 24 0xb064b65460526532b6a1b67164b061b06370b730b6a7a1b461b460b46052a63264b154b150b140b1b671b051b731b031
private theorem box19941_27_gram276_checked : box19941_27_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram275_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram276_run (by decide +kernel)

private def box19941_27_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram275_right.bind (run row19941Orientation.signs 32 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a630213061203210b6a761b460b4a6532153653275b164b1a3b143a1b6714351a051534170316370612075ba71bab6a7a5b4a1b460b46052a63254b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_27_gram277_run0 : Option (Grid 12) := box19941_27_gram277_run0Rows.map Grid.ofRows
private theorem box19941_27_gram277_run0_eq : (box19941_27_gram275_right.bind (run row19941Orientation.signs 32 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a630213061203210b6a761b460b4a6532153653275b164b1a3b143a1b6714351a051534170316370612075ba71bab6a7a5b4a1b460b46052a63254b150b140b1b671b051b731)) = box19941_27_gram277_run0 := by decide +kernel

private def box19941_27_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram277_run0.bind (run row19941Orientation.signs 32 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a63021306120))).map Grid.toRows)
private def box19941_27_gram277_run32 : Option (Grid 12) := box19941_27_gram277_run32Rows.map Grid.ofRows
private theorem box19941_27_gram277_run32_eq : (box19941_27_gram277_run0.bind (run row19941Orientation.signs 32 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a63021306120)) = box19941_27_gram277_run32 := by decide +kernel

private def box19941_27_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram277_run32.bind (run row19941Orientation.signs 30 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b06350626532))).map Grid.toRows)
private def box19941_27_gram277_run64 : Option (Grid 12) := box19941_27_gram277_run64Rows.map Grid.ofRows
private theorem box19941_27_gram277_run64_eq : (box19941_27_gram277_run32.bind (run row19941Orientation.signs 30 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b06350626532)) = box19941_27_gram277_run64 := by decide +kernel

private theorem box19941_27_gram277_run : box19941_27_gram275_right.bind (run row19941Orientation.signs 94 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a630213061203210b6a761b460b4a6532153653275b164b1a3b143a1b6714351a051534170316370612075ba71bab6a7a5b4a1b460b46052a63254b150b140b1b671b051b731) = box19941_27_gram277_run64 :=
  run_from_eq row19941Orientation.signs 32 62 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a630213061203210b6a761b460b4a6532153653275b164b1a3b143a1b6714351a051534170316370612075ba71bab6a7a5b4a1b460b46052a63254b150b140b1b671b051b731 box19941_27_gram277_run0_eq (run_from_eq row19941Orientation.signs 32 30 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a63021306120 box19941_27_gram277_run32_eq (box19941_27_gram277_run64_eq))

def box19941_27_gram277 : Tree 12 := .close 94 0x30a7a076a365a6b4a0b460b4b654b054b063536250626052653264b150b140b1b6a163b0b6306130321021b5b26561b460b4b654b054b0635062653264b1b6a163b0b630613021303210637561b460b4b6542153653264b1b6a121303210b6a7a675637561b421536152653264b1b671a34153416370a630213061203210b6a761b460b4a6532153653275b164b1a3b143a1b6714351a051534170316370612075ba71bab6a7a5b4a1b460b46052a63254b150b140b1b671b051b731
private theorem box19941_27_gram277_checked : box19941_27_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram277_run (by decide +kernel)

def box19941_27_gram275 : Tree 12 := .split 12 0xb6a7a653a253a3414351a251703143ba71baa5b4a1b454b1 1 11 (79060369421838) box19941_27_gram276 box19941_27_gram277
private theorem box19941_27_gram275_checked : box19941_27_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram275_run box19941_27_gram275_left_eq box19941_27_gram275_right_eq box19941_27_gram276_checked box19941_27_gram277_checked

private def box19941_27_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram274_right.bind (run row19941Orientation.signs 32 0x6152a6326532a2766375a6326532a2766375653263756532637565326375653275b1637072307210b6a76175b754a253a671a2517251703175ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram278_run0 : Option (Grid 12) := box19941_27_gram278_run0Rows.map Grid.ofRows
private theorem box19941_27_gram278_run0_eq : (box19941_27_gram274_right.bind (run row19941Orientation.signs 32 0x6152a6326532a2766375a6326532a2766375653263756532637565326375653275b1637072307210b6a76175b754a253a671a2517251703175ba74ba71baa5b4a1b454b1)) = box19941_27_gram278_run0 := by decide +kernel

private def box19941_27_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram278_run0.bind (run row19941Orientation.signs 2 0x6152a632))).map Grid.toRows)
private def box19941_27_gram278_run32 : Option (Grid 12) := box19941_27_gram278_run32Rows.map Grid.ofRows
private theorem box19941_27_gram278_run32_eq : (box19941_27_gram278_run0.bind (run row19941Orientation.signs 2 0x6152a632)) = box19941_27_gram278_run32 := by decide +kernel

private theorem box19941_27_gram278_run : box19941_27_gram274_right.bind (run row19941Orientation.signs 34 0x6152a6326532a2766375a6326532a2766375653263756532637565326375653275b1637072307210b6a76175b754a253a671a2517251703175ba74ba71baa5b4a1b454b1) = box19941_27_gram278_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x6152a6326532a2766375a6326532a2766375653263756532637565326375653275b1637072307210b6a76175b754a253a671a2517251703175ba74ba71baa5b4a1b454b1 box19941_27_gram278_run0_eq (box19941_27_gram278_run32_eq)

private def box19941_27_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram278_run32 0 0 1 11 (79060369421838) false).map Grid.toRows)
private def box19941_27_gram278_left : Option (Grid 12) := box19941_27_gram278_leftRows.map Grid.ofRows
private theorem box19941_27_gram278_left_eq : splitChild? row19941Orientation.signs box19941_27_gram278_run32 0 0 1 11 (79060369421838) false = box19941_27_gram278_left := by decide +kernel

private def box19941_27_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram278_run32 0 0 1 11 (79060369421838) true).map Grid.toRows)
private def box19941_27_gram278_right : Option (Grid 12) := box19941_27_gram278_rightRows.map Grid.ofRows
private theorem box19941_27_gram278_right_eq : splitChild? row19941Orientation.signs box19941_27_gram278_run32 0 0 1 11 (79060369421838) true = box19941_27_gram278_right := by decide +kernel

private def box19941_27_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram278_left.bind (run row19941Orientation.signs 13 0xb640b630637560b4605275b164b150b140b1b6a1b671b051b031))).map Grid.toRows)
private def box19941_27_gram279_run0 : Option (Grid 12) := box19941_27_gram279_run0Rows.map Grid.ofRows
private theorem box19941_27_gram279_run0_eq : (box19941_27_gram278_left.bind (run row19941Orientation.signs 13 0xb640b630637560b4605275b164b150b140b1b6a1b671b051b031)) = box19941_27_gram279_run0 := by decide +kernel

private theorem box19941_27_gram279_run : box19941_27_gram278_left.bind (run row19941Orientation.signs 13 0xb640b630637560b4605275b164b150b140b1b6a1b671b051b031) = box19941_27_gram279_run0 :=
  box19941_27_gram279_run0_eq

def box19941_27_gram279 : Tree 12 := .close 13 0xb640b630637560b4605275b164b150b140b1b6a1b671b051b031
private theorem box19941_27_gram279_checked : box19941_27_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram278_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram279_run (by decide +kernel)

private def box19941_27_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram278_right.bind (run row19941Orientation.signs 25 0x65a1a671a5716571756165a761a7a67561b4b654b673653275b164b1b7a1b6a175a1b67171ba6375a5b4a1b475b154b1b731))).map Grid.toRows)
private def box19941_27_gram280_run0 : Option (Grid 12) := box19941_27_gram280_run0Rows.map Grid.ofRows
private theorem box19941_27_gram280_run0_eq : (box19941_27_gram278_right.bind (run row19941Orientation.signs 25 0x65a1a671a5716571756165a761a7a67561b4b654b673653275b164b1b7a1b6a175a1b67171ba6375a5b4a1b475b154b1b731)) = box19941_27_gram280_run0 := by decide +kernel

private theorem box19941_27_gram280_run : box19941_27_gram278_right.bind (run row19941Orientation.signs 25 0x65a1a671a5716571756165a761a7a67561b4b654b673653275b164b1b7a1b6a175a1b67171ba6375a5b4a1b475b154b1b731) = box19941_27_gram280_run0 :=
  box19941_27_gram280_run0_eq

def box19941_27_gram280 : Tree 12 := .close 25 0x65a1a671a5716571756165a761a7a67561b4b654b673653275b164b1b7a1b6a175a1b67171ba6375a5b4a1b475b154b1b731
private theorem box19941_27_gram280_checked : box19941_27_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram280_run (by decide +kernel)

def box19941_27_gram278 : Tree 12 := .split 34 0x6152a6326532a2766375a6326532a2766375653263756532637565326375653275b1637072307210b6a76175b754a253a671a2517251703175ba74ba71baa5b4a1b454b1 1 11 (79060369421838) box19941_27_gram279 box19941_27_gram280
private theorem box19941_27_gram278_checked : box19941_27_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram278_run box19941_27_gram278_left_eq box19941_27_gram278_right_eq box19941_27_gram279_checked box19941_27_gram280_checked

def box19941_27_gram274 : Tree 12 := .split 9 0x615265326320605250b1b073703171baa1b4 4 11 (67764750603253) box19941_27_gram275 box19941_27_gram278
private theorem box19941_27_gram274_checked : box19941_27_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram268_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram274_run box19941_27_gram274_left_eq box19941_27_gram274_right_eq box19941_27_gram275_checked box19941_27_gram278_checked

def box19941_27_gram268 : Tree 12 := .split 12 0x6532657163206120605250b1b073708187b381b3a3b1b731 4 11 (62116941193960) box19941_27_gram269 box19941_27_gram274
private theorem box19941_27_gram268_checked : box19941_27_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram268_run box19941_27_gram268_left_eq box19941_27_gram268_right_eq box19941_27_gram269_checked box19941_27_gram274_checked

private def box19941_27_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram267_right.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_27_gram281_run0 : Option (Grid 12) := box19941_27_gram281_run0Rows.map Grid.ofRows
private theorem box19941_27_gram281_run0_eq : (box19941_27_gram267_right.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_27_gram281_run0 := by decide +kernel

private theorem box19941_27_gram281_run : box19941_27_gram267_right.bind (run row19941Orientation.signs 1 0x43ba) = box19941_27_gram281_run0 :=
  box19941_27_gram281_run0_eq

private def box19941_27_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram281_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram281_left : Option (Grid 12) := box19941_27_gram281_leftRows.map Grid.ofRows
private theorem box19941_27_gram281_left_eq : splitChild? row19941Orientation.signs box19941_27_gram281_run0 0 0 4 11 (62116941193960) false = box19941_27_gram281_left := by decide +kernel

private def box19941_27_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram281_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram281_right : Option (Grid 12) := box19941_27_gram281_rightRows.map Grid.ofRows
private theorem box19941_27_gram281_right_eq : splitChild? row19941Orientation.signs box19941_27_gram281_run0 0 0 4 11 (62116941193960) true = box19941_27_gram281_right := by decide +kernel

private def box19941_27_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram281_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1))).map Grid.toRows)
private def box19941_27_gram282_run0 : Option (Grid 12) := box19941_27_gram282_run0Rows.map Grid.ofRows
private theorem box19941_27_gram282_run0_eq : (box19941_27_gram281_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1)) = box19941_27_gram282_run0 := by decide +kernel

private theorem box19941_27_gram282_run : box19941_27_gram281_left.bind (run row19941Orientation.signs 3 0x10b3b04343b1) = box19941_27_gram282_run0 :=
  box19941_27_gram282_run0_eq

def box19941_27_gram282 : Tree 12 := .close 3 0x10b3b04343b1
private theorem box19941_27_gram282_checked : box19941_27_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram282_run (by decide +kernel)

private def box19941_27_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram281_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba))).map Grid.toRows)
private def box19941_27_gram283_run0 : Option (Grid 12) := box19941_27_gram283_run0Rows.map Grid.ofRows
private theorem box19941_27_gram283_run0_eq : (box19941_27_gram281_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba)) = box19941_27_gram283_run0 := by decide +kernel

private theorem box19941_27_gram283_run : box19941_27_gram281_right.bind (run row19941Orientation.signs 4 0x10b3b04343b143ba) = box19941_27_gram283_run0 :=
  box19941_27_gram283_run0_eq

def box19941_27_gram283 : Tree 12 := .close 4 0x10b3b04343b143ba
private theorem box19941_27_gram283_checked : box19941_27_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram283_run (by decide +kernel)

def box19941_27_gram281 : Tree 12 := .split 1 0x43ba 4 11 (62116941193960) box19941_27_gram282 box19941_27_gram283
private theorem box19941_27_gram281_checked : box19941_27_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram267_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram281_run box19941_27_gram281_left_eq box19941_27_gram281_right_eq box19941_27_gram282_checked box19941_27_gram283_checked

def box19941_27_gram267 : Tree 12 := .split 2 0xa1b4b051 3 11 (-107299416468304) box19941_27_gram268 box19941_27_gram281
theorem box19941_27_gram267_checked : box19941_27_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram266_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram267_run box19941_27_gram267_left_eq box19941_27_gram267_right_eq box19941_27_gram268_checked box19941_27_gram281_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
