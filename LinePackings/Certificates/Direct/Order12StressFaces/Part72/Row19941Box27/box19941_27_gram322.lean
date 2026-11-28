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
private def box19941_27_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram321_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram322_run0 : Option (Grid 12) := box19941_27_gram322_run0Rows.map Grid.ofRows
private theorem box19941_27_gram322_run0_eq : (box19941_27_gram321_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram322_run0 := by decide +kernel

private theorem box19941_27_gram322_run : box19941_27_gram321_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram322_run0 :=
  box19941_27_gram322_run0_eq

private def box19941_27_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram322_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram322_left : Option (Grid 12) := box19941_27_gram322_leftRows.map Grid.ofRows
private theorem box19941_27_gram322_left_eq : splitChild? row19941Orientation.signs box19941_27_gram322_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram322_left := by decide +kernel

private def box19941_27_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram322_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram322_right : Option (Grid 12) := box19941_27_gram322_rightRows.map Grid.ofRows
private theorem box19941_27_gram322_right_eq : splitChild? row19941Orientation.signs box19941_27_gram322_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram322_right := by decide +kernel

private def box19941_27_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram322_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_27_gram323_run0 : Option (Grid 12) := box19941_27_gram323_run0Rows.map Grid.ofRows
private theorem box19941_27_gram323_run0_eq : (box19941_27_gram322_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_27_gram323_run0 := by decide +kernel

private theorem box19941_27_gram323_run : box19941_27_gram322_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_27_gram323_run0 :=
  box19941_27_gram323_run0_eq

private def box19941_27_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram323_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram323_left : Option (Grid 12) := box19941_27_gram323_leftRows.map Grid.ofRows
private theorem box19941_27_gram323_left_eq : splitChild? row19941Orientation.signs box19941_27_gram323_run0 0 0 4 11 (96003797649717) false = box19941_27_gram323_left := by decide +kernel

private def box19941_27_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram323_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram323_right : Option (Grid 12) := box19941_27_gram323_rightRows.map Grid.ofRows
private theorem box19941_27_gram323_right_eq : splitChild? row19941Orientation.signs box19941_27_gram323_run0 0 0 4 11 (96003797649717) true = box19941_27_gram323_right := by decide +kernel

private theorem box19941_27_gram324_run : box19941_27_gram323_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram323_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram323_left

private def box19941_27_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram323_left 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram324_left : Option (Grid 12) := box19941_27_gram324_leftRows.map Grid.ofRows
private theorem box19941_27_gram324_left_eq : splitChild? row19941Orientation.signs box19941_27_gram323_left 0 0 1 11 (84708178831131) false = box19941_27_gram324_left := by decide +kernel

private def box19941_27_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram323_left 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram324_right : Option (Grid 12) := box19941_27_gram324_rightRows.map Grid.ofRows
private theorem box19941_27_gram324_right_eq : splitChild? row19941Orientation.signs box19941_27_gram323_left 0 0 1 11 (84708178831131) true = box19941_27_gram324_right := by decide +kernel

private def box19941_27_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram324_left.bind (run row19941Orientation.signs 32 0x65326320605250b1b073703171ba70b4b754b07340b1657174ba70b4b754b07340b175ba74ba71ba70b4b754b07340b174ba70b4b754b07374ba70b4b75475ba74baa5b1a1b454b1b051b731))).map Grid.toRows)
private def box19941_27_gram325_run0 : Option (Grid 12) := box19941_27_gram325_run0Rows.map Grid.ofRows
private theorem box19941_27_gram325_run0_eq : (box19941_27_gram324_left.bind (run row19941Orientation.signs 32 0x65326320605250b1b073703171ba70b4b754b07340b1657174ba70b4b754b07340b175ba74ba71ba70b4b754b07340b174ba70b4b754b07374ba70b4b75475ba74baa5b1a1b454b1b051b731)) = box19941_27_gram325_run0 := by decide +kernel

private def box19941_27_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram325_run0.bind (run row19941Orientation.signs 6 0x65326320605250b1b0737031))).map Grid.toRows)
private def box19941_27_gram325_run32 : Option (Grid 12) := box19941_27_gram325_run32Rows.map Grid.ofRows
private theorem box19941_27_gram325_run32_eq : (box19941_27_gram325_run0.bind (run row19941Orientation.signs 6 0x65326320605250b1b0737031)) = box19941_27_gram325_run32 := by decide +kernel

private theorem box19941_27_gram325_run : box19941_27_gram324_left.bind (run row19941Orientation.signs 38 0x65326320605250b1b073703171ba70b4b754b07340b1657174ba70b4b754b07340b175ba74ba71ba70b4b754b07340b174ba70b4b754b07374ba70b4b75475ba74baa5b1a1b454b1b051b731) = box19941_27_gram325_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x65326320605250b1b073703171ba70b4b754b07340b1657174ba70b4b754b07340b175ba74ba71ba70b4b754b07340b174ba70b4b754b07374ba70b4b75475ba74baa5b1a1b454b1b051b731 box19941_27_gram325_run0_eq (box19941_27_gram325_run32_eq)

private def box19941_27_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram325_run32 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram325_left : Option (Grid 12) := box19941_27_gram325_leftRows.map Grid.ofRows
private theorem box19941_27_gram325_left_eq : splitChild? row19941Orientation.signs box19941_27_gram325_run32 0 0 3 11 (-107299416468304) false = box19941_27_gram325_left := by decide +kernel

private def box19941_27_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram325_run32 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram325_right : Option (Grid 12) := box19941_27_gram325_rightRows.map Grid.ofRows
private theorem box19941_27_gram325_right_eq : splitChild? row19941Orientation.signs box19941_27_gram325_run32 0 0 3 11 (-107299416468304) true = box19941_27_gram325_right := by decide +kernel

private def box19941_27_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram325_left.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4a6749174b74164b074bab6a797b491a4a974a67464b1b6717251b741754174bab6a7b7a1b74174baa051b741612074ba605250b140b1b74174ba71bab073b731))).map Grid.toRows)
private def box19941_27_gram326_run0 : Option (Grid 12) := box19941_27_gram326_run0Rows.map Grid.ofRows
private theorem box19941_27_gram326_run0_eq : (box19941_27_gram325_left.bind (run row19941Orientation.signs 32 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4a6749174b74164b074bab6a797b491a4a974a67464b1b6717251b741754174bab6a7b7a1b74174baa051b741612074ba605250b140b1b74174ba71bab073b731)) = box19941_27_gram326_run0 := by decide +kernel

private def box19941_27_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram326_run0.bind (run row19941Orientation.signs 23 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4))).map Grid.toRows)
private def box19941_27_gram326_run32 : Option (Grid 12) := box19941_27_gram326_run32Rows.map Grid.ofRows
private theorem box19941_27_gram326_run32_eq : (box19941_27_gram326_run0.bind (run row19941Orientation.signs 23 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4)) = box19941_27_gram326_run32 := by decide +kernel

private theorem box19941_27_gram326_run : box19941_27_gram325_left.bind (run row19941Orientation.signs 55 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4a6749174b74164b074bab6a797b491a4a974a67464b1b6717251b741754174bab6a7b7a1b74174baa051b741612074ba605250b140b1b74174ba71bab073b731) = box19941_27_gram326_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4a6749174b74164b074bab6a797b491a4a974a67464b1b6717251b741754174bab6a7b7a1b74174baa051b741612074ba605250b140b1b74174ba71bab073b731 box19941_27_gram326_run0_eq (box19941_27_gram326_run32_eq)

def box19941_27_gram326 : Tree 12 := .close 55 0xa940a910a096a0766094a974a67491749074a964906274b164b160b1b67192719761b741904161b074bab6a761b4a6749174b74164b074bab6a797b491a4a974a67464b1b6717251b741754174bab6a7b7a1b74174baa051b741612074ba605250b140b1b74174ba71bab073b731
private theorem box19941_27_gram326_checked : box19941_27_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram325_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram326_run (by decide +kernel)

private def box19941_27_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram325_right.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_27_gram327_run0 : Option (Grid 12) := box19941_27_gram327_run0Rows.map Grid.ofRows
private theorem box19941_27_gram327_run0_eq : (box19941_27_gram325_right.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_27_gram327_run0 := by decide +kernel

private theorem box19941_27_gram327_run : box19941_27_gram325_right.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_27_gram327_run0 :=
  box19941_27_gram327_run0_eq

def box19941_27_gram327 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_27_gram327_checked : box19941_27_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram325_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram327_run (by decide +kernel)

def box19941_27_gram325 : Tree 12 := .split 38 0x65326320605250b1b073703171ba70b4b754b07340b1657174ba70b4b754b07340b175ba74ba71ba70b4b754b07340b174ba70b4b754b07374ba70b4b75475ba74baa5b1a1b454b1b051b731 3 11 (-107299416468304) box19941_27_gram326 box19941_27_gram327
private theorem box19941_27_gram325_checked : box19941_27_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram325_run box19941_27_gram325_left_eq box19941_27_gram325_right_eq box19941_27_gram326_checked box19941_27_gram327_checked

private def box19941_27_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram324_right.bind (run row19941Orientation.signs 17 0x6532657163206120605250b17031b073a5b1708171baa1b487b381b3b251b051b731))).map Grid.toRows)
private def box19941_27_gram328_run0 : Option (Grid 12) := box19941_27_gram328_run0Rows.map Grid.ofRows
private theorem box19941_27_gram328_run0_eq : (box19941_27_gram324_right.bind (run row19941Orientation.signs 17 0x6532657163206120605250b17031b073a5b1708171baa1b487b381b3b251b051b731)) = box19941_27_gram328_run0 := by decide +kernel

private theorem box19941_27_gram328_run : box19941_27_gram324_right.bind (run row19941Orientation.signs 17 0x6532657163206120605250b17031b073a5b1708171baa1b487b381b3b251b051b731) = box19941_27_gram328_run0 :=
  box19941_27_gram328_run0_eq

private def box19941_27_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram328_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram328_left : Option (Grid 12) := box19941_27_gram328_leftRows.map Grid.ofRows
private theorem box19941_27_gram328_left_eq : splitChild? row19941Orientation.signs box19941_27_gram328_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram328_left := by decide +kernel

private def box19941_27_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram328_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram328_right : Option (Grid 12) := box19941_27_gram328_rightRows.map Grid.ofRows
private theorem box19941_27_gram328_right_eq : splitChild? row19941Orientation.signs box19941_27_gram328_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram328_right := by decide +kernel

private def box19941_27_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram328_left.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b387b380739781b671b74174ba91a4a974a67487b3b74164b074bab6a7a65361526532b741632074ba8173605250b140b1b671b74174ba87b381b3b073a3b1b731))).map Grid.toRows)
private def box19941_27_gram329_run0 : Option (Grid 12) := box19941_27_gram329_run0Rows.map Grid.ofRows
private theorem box19941_27_gram329_run0_eq : (box19941_27_gram328_left.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b387b380739781b671b74174ba91a4a974a67487b3b74164b074bab6a7a65361526532b741632074ba8173605250b140b1b671b74174ba87b381b3b073a3b1b731)) = box19941_27_gram329_run0 := by decide +kernel

private def box19941_27_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram329_run0.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b3))).map Grid.toRows)
private def box19941_27_gram329_run32 : Option (Grid 12) := box19941_27_gram329_run32Rows.map Grid.ofRows
private theorem box19941_27_gram329_run32_eq : (box19941_27_gram329_run0.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b3)) = box19941_27_gram329_run32 := by decide +kernel

private def box19941_27_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram329_run32.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b46094))).map Grid.toRows)
private def box19941_27_gram329_run64 : Option (Grid 12) := box19941_27_gram329_run64Rows.map Grid.ofRows
private theorem box19941_27_gram329_run64_eq : (box19941_27_gram329_run32.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b46094)) = box19941_27_gram329_run64 := by decide +kernel

private def box19941_27_gram329_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram329_run64.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b741))).map Grid.toRows)
private def box19941_27_gram329_run96 : Option (Grid 12) := box19941_27_gram329_run96Rows.map Grid.ofRows
private theorem box19941_27_gram329_run96_eq : (box19941_27_gram329_run64.bind (run row19941Orientation.signs 32 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b741)) = box19941_27_gram329_run96 := by decide +kernel

private def box19941_27_gram329_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram329_run96.bind (run row19941Orientation.signs 2 0xa971a961))).map Grid.toRows)
private def box19941_27_gram329_run128 : Option (Grid 12) := box19941_27_gram329_run128Rows.map Grid.ofRows
private theorem box19941_27_gram329_run128_eq : (box19941_27_gram329_run96.bind (run row19941Orientation.signs 2 0xa971a961)) = box19941_27_gram329_run128 := by decide +kernel

private theorem box19941_27_gram329_run : box19941_27_gram328_left.bind (run row19941Orientation.signs 130 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b387b380739781b671b74174ba91a4a974a67487b3b74164b074bab6a7a65361526532b741632074ba8173605250b140b1b671b74174ba87b381b3b073a3b1b731) = box19941_27_gram329_run128 :=
  run_from_eq row19941Orientation.signs 32 98 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b387b380739781b671b74174ba91a4a974a67487b3b74164b074bab6a7a65361526532b741632074ba8173605250b140b1b671b74174ba87b381b3b073a3b1b731 box19941_27_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 66 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b3 box19941_27_gram329_run32_eq (run_from_eq row19941Orientation.signs 32 34 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b46094 box19941_27_gram329_run64_eq (run_from_eq row19941Orientation.signs 32 2 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b741 box19941_27_gram329_run96_eq (box19941_27_gram329_run128_eq))))

def box19941_27_gram329 : Tree 12 := .close 130 0xa971a9619731a19071909180a94097408140713061208410931074ba40972196a096a07661b470946094a974a67491749074807390626152653292b140b1b691b091b74163b0b6908490749064908190b980918061806370974074bab6a7b265709460949174907487b38073906292b1b69186919761b741b980618074bab26561b460949174907487b38073906264b192b186919081b6719761b74174bab6a7b26561b460b4b974a674917487b39781b671b741904164b0618074bab6a786a79174a8b387b380739781b671b74174ba91a4a974a67487b3b74164b074bab6a7a65361526532b741632074ba8173605250b140b1b671b74174ba87b381b3b073a3b1b731
private theorem box19941_27_gram329_checked : box19941_27_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram328_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram329_run (by decide +kernel)

private def box19941_27_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram328_right.bind (run row19941Orientation.signs 32 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a67487b3b671b74164b074bab671b74174bab74174bab6a7a653b74174baa3b7b74174bab74174bab74174ba61526532b741632074ba605250b140b1b73081b3b073))).map Grid.toRows)
private def box19941_27_gram330_run0 : Option (Grid 12) := box19941_27_gram330_run0Rows.map Grid.ofRows
private theorem box19941_27_gram330_run0_eq : (box19941_27_gram328_right.bind (run row19941Orientation.signs 32 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a67487b3b671b74164b074bab671b74174bab74174bab6a7a653b74174baa3b7b74174bab74174bab74174ba61526532b741632074ba605250b140b1b73081b3b073)) = box19941_27_gram330_run0 := by decide +kernel

private def box19941_27_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram330_run0.bind (run row19941Orientation.signs 32 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a674))).map Grid.toRows)
private def box19941_27_gram330_run32 : Option (Grid 12) := box19941_27_gram330_run32Rows.map Grid.ofRows
private theorem box19941_27_gram330_run32_eq : (box19941_27_gram330_run0.bind (run row19941Orientation.signs 32 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a674)) = box19941_27_gram330_run32 := by decide +kernel

private theorem box19941_27_gram330_run : box19941_27_gram328_right.bind (run row19941Orientation.signs 64 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a67487b3b671b74164b074bab671b74174bab74174bab6a7a653b74174baa3b7b74174bab74174bab74174ba61526532b741632074ba605250b140b1b73081b3b073) = box19941_27_gram330_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a67487b3b671b74164b074bab671b74174bab74174bab6a7a653b74174baa3b7b74174bab74174bab74174ba61526532b741632074ba605250b140b1b73081b3b073 box19941_27_gram330_run0_eq (box19941_27_gram330_run32_eq)

private def box19941_27_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram330_run32 0 0 4 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram330_left : Option (Grid 12) := box19941_27_gram330_leftRows.map Grid.ofRows
private theorem box19941_27_gram330_left_eq : splitChild? row19941Orientation.signs box19941_27_gram330_run32 0 0 4 11 (84708178831131) false = box19941_27_gram330_left := by decide +kernel

private def box19941_27_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram330_run32 0 0 4 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram330_right : Option (Grid 12) := box19941_27_gram330_rightRows.map Grid.ofRows
private theorem box19941_27_gram330_right_eq : splitChild? row19941Orientation.signs box19941_27_gram330_run32 0 0 4 11 (84708178831131) true = box19941_27_gram330_right := by decide +kernel

private def box19941_27_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram330_left.bind (run row19941Orientation.signs 26 0xb26565b3b263b65353626532b6a163b061203210b6a721b5a1b461b460b4b2535362b63264b140b1b671b7412130632061203210))).map Grid.toRows)
private def box19941_27_gram331_run0 : Option (Grid 12) := box19941_27_gram331_run0Rows.map Grid.ofRows
private theorem box19941_27_gram331_run0_eq : (box19941_27_gram330_left.bind (run row19941Orientation.signs 26 0xb26565b3b263b65353626532b6a163b061203210b6a721b5a1b461b460b4b2535362b63264b140b1b671b7412130632061203210)) = box19941_27_gram331_run0 := by decide +kernel

private theorem box19941_27_gram331_run : box19941_27_gram330_left.bind (run row19941Orientation.signs 26 0xb26565b3b263b65353626532b6a163b061203210b6a721b5a1b461b460b4b2535362b63264b140b1b671b7412130632061203210) = box19941_27_gram331_run0 :=
  box19941_27_gram331_run0_eq

def box19941_27_gram331 : Tree 12 := .close 26 0xb26565b3b263b65353626532b6a163b061203210b6a721b5a1b461b460b4b2535362b63264b140b1b671b7412130632061203210
private theorem box19941_27_gram331_checked : box19941_27_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram331_run (by decide +kernel)

private def box19941_27_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram330_right.bind (run row19941Orientation.signs 28 0xa971a961974074ba61a7a675a9b4a5b475b4a1b461b4a674917490749062b632653264b154b192b140b19081b6719761b741632061203210))).map Grid.toRows)
private def box19941_27_gram332_run0 : Option (Grid 12) := box19941_27_gram332_run0Rows.map Grid.ofRows
private theorem box19941_27_gram332_run0_eq : (box19941_27_gram330_right.bind (run row19941Orientation.signs 28 0xa971a961974074ba61a7a675a9b4a5b475b4a1b461b4a674917490749062b632653264b154b192b140b19081b6719761b741632061203210)) = box19941_27_gram332_run0 := by decide +kernel

private theorem box19941_27_gram332_run : box19941_27_gram330_right.bind (run row19941Orientation.signs 28 0xa971a961974074ba61a7a675a9b4a5b475b4a1b461b4a674917490749062b632653264b154b192b140b19081b6719761b741632061203210) = box19941_27_gram332_run0 :=
  box19941_27_gram332_run0_eq

def box19941_27_gram332 : Tree 12 := .close 28 0xa971a961974074ba61a7a675a9b4a5b475b4a1b461b4a674917490749062b632653264b154b192b140b19081b6719761b741632061203210
private theorem box19941_27_gram332_checked : box19941_27_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram330_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram332_run (by decide +kernel)

def box19941_27_gram330 : Tree 12 := .split 64 0x74bab6a721b561b460b4a6749174b2539781b671b741904164b0612074bab6a7b26560b4a67491749781b671b74164b0612074bab6a760b491a4b974a974a67487b3b671b74164b074bab671b74174bab74174bab6a7a653b74174baa3b7b74174bab74174bab74174ba61526532b741632074ba605250b140b1b73081b3b073 4 11 (84708178831131) box19941_27_gram331 box19941_27_gram332
private theorem box19941_27_gram330_checked : box19941_27_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram328_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram330_run box19941_27_gram330_left_eq box19941_27_gram330_right_eq box19941_27_gram331_checked box19941_27_gram332_checked

def box19941_27_gram328 : Tree 12 := .split 17 0x6532657163206120605250b17031b073a5b1708171baa1b487b381b3b251b051b731 3 11 (-107299416468304) box19941_27_gram329 box19941_27_gram330
private theorem box19941_27_gram328_checked : box19941_27_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram324_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram328_run box19941_27_gram328_left_eq box19941_27_gram328_right_eq box19941_27_gram329_checked box19941_27_gram330_checked

def box19941_27_gram324 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram325 box19941_27_gram328
private theorem box19941_27_gram324_checked : box19941_27_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram324_run box19941_27_gram324_left_eq box19941_27_gram324_right_eq box19941_27_gram325_checked box19941_27_gram328_checked

private def box19941_27_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram323_right.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab74174ba71bab74174baa1b4))).map Grid.toRows)
private def box19941_27_gram333_run0 : Option (Grid 12) := box19941_27_gram333_run0Rows.map Grid.ofRows
private theorem box19941_27_gram333_run0_eq : (box19941_27_gram323_right.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab74174ba71bab74174baa1b4)) = box19941_27_gram333_run0 := by decide +kernel

private theorem box19941_27_gram333_run : box19941_27_gram323_right.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab74174ba71bab74174baa1b4) = box19941_27_gram333_run0 :=
  box19941_27_gram333_run0_eq

def box19941_27_gram333 : Tree 12 := .close 11 0xba71b74174bab74174bab74174ba71bab74174baa1b4
private theorem box19941_27_gram333_checked : box19941_27_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram323_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram333_run (by decide +kernel)

def box19941_27_gram323 : Tree 12 := .split 1 0xb731 4 11 (96003797649717) box19941_27_gram324 box19941_27_gram333
private theorem box19941_27_gram323_checked : box19941_27_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram322_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram323_run box19941_27_gram323_left_eq box19941_27_gram323_right_eq box19941_27_gram324_checked box19941_27_gram333_checked

private def box19941_27_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram322_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_27_gram334_run0 : Option (Grid 12) := box19941_27_gram334_run0Rows.map Grid.ofRows
private theorem box19941_27_gram334_run0_eq : (box19941_27_gram322_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_27_gram334_run0 := by decide +kernel

private theorem box19941_27_gram334_run : box19941_27_gram322_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_27_gram334_run0 :=
  box19941_27_gram334_run0_eq

private def box19941_27_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram334_left : Option (Grid 12) := box19941_27_gram334_leftRows.map Grid.ofRows
private theorem box19941_27_gram334_left_eq : splitChild? row19941Orientation.signs box19941_27_gram334_run0 0 0 4 11 (96003797649717) false = box19941_27_gram334_left := by decide +kernel

private def box19941_27_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram334_right : Option (Grid 12) := box19941_27_gram334_rightRows.map Grid.ofRows
private theorem box19941_27_gram334_right_eq : splitChild? row19941Orientation.signs box19941_27_gram334_run0 0 0 4 11 (96003797649717) true = box19941_27_gram334_right := by decide +kernel

private theorem box19941_27_gram335_run : box19941_27_gram334_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram334_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram334_left

private def box19941_27_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_left 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram335_left : Option (Grid 12) := box19941_27_gram335_leftRows.map Grid.ofRows
private theorem box19941_27_gram335_left_eq : splitChild? row19941Orientation.signs box19941_27_gram334_left 0 0 1 11 (84708178831131) false = box19941_27_gram335_left := by decide +kernel

private def box19941_27_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_left 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram335_right : Option (Grid 12) := box19941_27_gram335_rightRows.map Grid.ofRows
private theorem box19941_27_gram335_right_eq : splitChild? row19941Orientation.signs box19941_27_gram334_left 0 0 1 11 (84708178831131) true = box19941_27_gram335_right := by decide +kernel

private def box19941_27_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram335_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_27_gram336_run0 : Option (Grid 12) := box19941_27_gram336_run0Rows.map Grid.ofRows
private theorem box19941_27_gram336_run0_eq : (box19941_27_gram335_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_27_gram336_run0 := by decide +kernel

private theorem box19941_27_gram336_run : box19941_27_gram335_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_27_gram336_run0 :=
  box19941_27_gram336_run0_eq

def box19941_27_gram336 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_27_gram336_checked : box19941_27_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram335_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram336_run (by decide +kernel)

private def box19941_27_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram335_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_27_gram337_run0 : Option (Grid 12) := box19941_27_gram337_run0Rows.map Grid.ofRows
private theorem box19941_27_gram337_run0_eq : (box19941_27_gram335_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_27_gram337_run0 := by decide +kernel

private theorem box19941_27_gram337_run : box19941_27_gram335_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_27_gram337_run0 :=
  box19941_27_gram337_run0_eq

def box19941_27_gram337 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_27_gram337_checked : box19941_27_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram337_run (by decide +kernel)

def box19941_27_gram335 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram336 box19941_27_gram337
private theorem box19941_27_gram335_checked : box19941_27_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram334_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram335_run box19941_27_gram335_left_eq box19941_27_gram335_right_eq box19941_27_gram336_checked box19941_27_gram337_checked

private theorem box19941_27_gram338_run : box19941_27_gram334_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram334_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram334_right

private def box19941_27_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_right 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram338_left : Option (Grid 12) := box19941_27_gram338_leftRows.map Grid.ofRows
private theorem box19941_27_gram338_left_eq : splitChild? row19941Orientation.signs box19941_27_gram334_right 0 0 1 11 (84708178831131) false = box19941_27_gram338_left := by decide +kernel

private def box19941_27_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram334_right 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram338_right : Option (Grid 12) := box19941_27_gram338_rightRows.map Grid.ofRows
private theorem box19941_27_gram338_right_eq : splitChild? row19941Orientation.signs box19941_27_gram334_right 0 0 1 11 (84708178831131) true = box19941_27_gram338_right := by decide +kernel

private def box19941_27_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram338_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_27_gram339_run0 : Option (Grid 12) := box19941_27_gram339_run0Rows.map Grid.ofRows
private theorem box19941_27_gram339_run0_eq : (box19941_27_gram338_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_27_gram339_run0 := by decide +kernel

private theorem box19941_27_gram339_run : box19941_27_gram338_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_27_gram339_run0 :=
  box19941_27_gram339_run0_eq

def box19941_27_gram339 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_27_gram339_checked : box19941_27_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram338_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram339_run (by decide +kernel)

private def box19941_27_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram338_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_27_gram340_run0 : Option (Grid 12) := box19941_27_gram340_run0Rows.map Grid.ofRows
private theorem box19941_27_gram340_run0_eq : (box19941_27_gram338_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_27_gram340_run0 := by decide +kernel

private theorem box19941_27_gram340_run : box19941_27_gram338_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_27_gram340_run0 :=
  box19941_27_gram340_run0_eq

def box19941_27_gram340 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_27_gram340_checked : box19941_27_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram338_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram340_run (by decide +kernel)

def box19941_27_gram338 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram339 box19941_27_gram340
private theorem box19941_27_gram338_checked : box19941_27_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram334_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram338_run box19941_27_gram338_left_eq box19941_27_gram338_right_eq box19941_27_gram339_checked box19941_27_gram340_checked

def box19941_27_gram334 : Tree 12 := .split 1 0xb083 4 11 (96003797649717) box19941_27_gram335 box19941_27_gram338
private theorem box19941_27_gram334_checked : box19941_27_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram322_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram334_run box19941_27_gram334_left_eq box19941_27_gram334_right_eq box19941_27_gram335_checked box19941_27_gram338_checked

def box19941_27_gram322 : Tree 12 := .split 1 0xb051 3 11 (-96003797649718) box19941_27_gram323 box19941_27_gram334
theorem box19941_27_gram322_checked : box19941_27_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram321_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram322_run box19941_27_gram322_left_eq box19941_27_gram322_right_eq box19941_27_gram323_checked box19941_27_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
