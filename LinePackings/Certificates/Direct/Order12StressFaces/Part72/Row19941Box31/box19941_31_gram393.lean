module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram392_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_31_gram393_run0 : Option (Grid 12) := box19941_31_gram393_run0Rows.map Grid.ofRows
private theorem box19941_31_gram393_run0_eq : (box19941_31_gram392_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_31_gram393_run0 := by decide +kernel

private theorem box19941_31_gram393_run : box19941_31_gram392_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_31_gram393_run0 :=
  box19941_31_gram393_run0_eq

private def box19941_31_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram393_run0 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram393_left : Option (Grid 12) := box19941_31_gram393_leftRows.map Grid.ofRows
private theorem box19941_31_gram393_left_eq : splitChild? row19941Orientation.signs box19941_31_gram393_run0 0 0 4 11 (97653386698533) false = box19941_31_gram393_left := by decide +kernel

private def box19941_31_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram393_run0 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram393_right : Option (Grid 12) := box19941_31_gram393_rightRows.map Grid.ofRows
private theorem box19941_31_gram393_right_eq : splitChild? row19941Orientation.signs box19941_31_gram393_run0 0 0 4 11 (97653386698533) true = box19941_31_gram393_right := by decide +kernel

private theorem box19941_31_gram394_run : box19941_31_gram393_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram393_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram393_left

private def box19941_31_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram393_left 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram394_left : Option (Grid 12) := box19941_31_gram394_leftRows.map Grid.ofRows
private theorem box19941_31_gram394_left_eq : splitChild? row19941Orientation.signs box19941_31_gram393_left 0 0 1 11 (86448839603442) false = box19941_31_gram394_left := by decide +kernel

private def box19941_31_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram393_left 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram394_right : Option (Grid 12) := box19941_31_gram394_rightRows.map Grid.ofRows
private theorem box19941_31_gram394_right_eq : splitChild? row19941Orientation.signs box19941_31_gram393_left 0 0 1 11 (86448839603442) true = box19941_31_gram394_right := by decide +kernel

private def box19941_31_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram394_left.bind (run row19941Orientation.signs 7 0x74ba71baa1b4b652b251b051b731))).map Grid.toRows)
private def box19941_31_gram395_run0 : Option (Grid 12) := box19941_31_gram395_run0Rows.map Grid.ofRows
private theorem box19941_31_gram395_run0_eq : (box19941_31_gram394_left.bind (run row19941Orientation.signs 7 0x74ba71baa1b4b652b251b051b731)) = box19941_31_gram395_run0 := by decide +kernel

private theorem box19941_31_gram395_run : box19941_31_gram394_left.bind (run row19941Orientation.signs 7 0x74ba71baa1b4b652b251b051b731) = box19941_31_gram395_run0 :=
  box19941_31_gram395_run0_eq

private def box19941_31_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram395_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram395_left : Option (Grid 12) := box19941_31_gram395_leftRows.map Grid.ofRows
private theorem box19941_31_gram395_left_eq : splitChild? row19941Orientation.signs box19941_31_gram395_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram395_left := by decide +kernel

private def box19941_31_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram395_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram395_right : Option (Grid 12) := box19941_31_gram395_rightRows.map Grid.ofRows
private theorem box19941_31_gram395_right_eq : splitChild? row19941Orientation.signs box19941_31_gram395_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram395_right := by decide +kernel

private def box19941_31_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram395_left.bind (run row19941Orientation.signs 13 0x6052653250b1b0736571703174ba71ba63b870b481b3b671b731))).map Grid.toRows)
private def box19941_31_gram396_run0 : Option (Grid 12) := box19941_31_gram396_run0Rows.map Grid.ofRows
private theorem box19941_31_gram396_run0_eq : (box19941_31_gram395_left.bind (run row19941Orientation.signs 13 0x6052653250b1b0736571703174ba71ba63b870b481b3b671b731)) = box19941_31_gram396_run0 := by decide +kernel

private theorem box19941_31_gram396_run : box19941_31_gram395_left.bind (run row19941Orientation.signs 13 0x6052653250b1b0736571703174ba71ba63b870b481b3b671b731) = box19941_31_gram396_run0 :=
  box19941_31_gram396_run0_eq

private def box19941_31_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram396_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram396_left : Option (Grid 12) := box19941_31_gram396_leftRows.map Grid.ofRows
private theorem box19941_31_gram396_left_eq : splitChild? row19941Orientation.signs box19941_31_gram396_run0 0 0 4 11 (86448839603442) false = box19941_31_gram396_left := by decide +kernel

private def box19941_31_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram396_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram396_right : Option (Grid 12) := box19941_31_gram396_rightRows.map Grid.ofRows
private theorem box19941_31_gram396_right_eq : splitChild? row19941Orientation.signs box19941_31_gram396_run0 0 0 4 11 (86448839603442) true = box19941_31_gram396_right := by decide +kernel

private def box19941_31_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram396_left.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a67487b3807375b164b1b7a1b671b74174ba617587b361526532b741637074baa8b38173a3b14351a051b741703175ba74ba71baa9b4a5b4a1b487b354b140b1b741))).map Grid.toRows)
private def box19941_31_gram397_run0 : Option (Grid 12) := box19941_31_gram397_run0Rows.map Grid.ofRows
private theorem box19941_31_gram397_run0_eq : (box19941_31_gram396_left.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a67487b3807375b164b1b7a1b671b74174ba617587b361526532b741637074baa8b38173a3b14351a051b741703175ba74ba71baa9b4a5b4a1b487b354b140b1b741)) = box19941_31_gram397_run0 := by decide +kernel

private def box19941_31_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram397_run0.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a674))).map Grid.toRows)
private def box19941_31_gram397_run32 : Option (Grid 12) := box19941_31_gram397_run32Rows.map Grid.ofRows
private theorem box19941_31_gram397_run32_eq : (box19941_31_gram397_run0.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a674)) = box19941_31_gram397_run32 := by decide +kernel

private def box19941_31_gram397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram397_run32.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b741903140316180637021303210))).map Grid.toRows)
private def box19941_31_gram397_run64 : Option (Grid 12) := box19941_31_gram397_run64Rows.map Grid.ofRows
private theorem box19941_31_gram397_run64_eq : (box19941_31_gram397_run32.bind (run row19941Orientation.signs 32 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b741903140316180637021303210)) = box19941_31_gram397_run64 := by decide +kernel

private def box19941_31_gram397_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram397_run64.bind (run row19941Orientation.signs 9 0xa096a0949074906297a1a971a96192614031))).map Grid.toRows)
private def box19941_31_gram397_run96 : Option (Grid 12) := box19941_31_gram397_run96Rows.map Grid.ofRows
private theorem box19941_31_gram397_run96_eq : (box19941_31_gram397_run64.bind (run row19941Orientation.signs 9 0xa096a0949074906297a1a971a96192614031)) = box19941_31_gram397_run96 := by decide +kernel

private theorem box19941_31_gram397_run : box19941_31_gram396_left.bind (run row19941Orientation.signs 105 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a67487b3807375b164b1b7a1b671b74174ba617587b361526532b741637074baa8b38173a3b14351a051b741703175ba74ba71baa9b4a5b4a1b487b354b140b1b741) = box19941_31_gram397_run96 :=
  run_from_eq row19941Orientation.signs 32 73 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a67487b3807375b164b1b7a1b671b74174ba617587b361526532b741637074baa8b38173a3b14351a051b741703175ba74ba71baa9b4a5b4a1b487b354b140b1b741 box19941_31_gram397_run0_eq (run_from_eq row19941Orientation.signs 32 41 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a674 box19941_31_gram397_run32_eq (run_from_eq row19941Orientation.signs 32 9 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b741903140316180637021303210 box19941_31_gram397_run64_eq (box19941_31_gram397_run96_eq)))

def box19941_31_gram397 : Tree 12 := .close 105 0xa096a0949074906297a1a971a961926140317490918097402130321074ba61a7219661b460b4a674917490748173807390626152653264b192b19081b67143719761b251b74190314031618063702130321074bab6a786a764a721b59375b26597b461b460b495a491a4b974a97487b3817380736532a6b164b1b6714371b7416180637074bab6a786a7617560b4b674a67487b3807375b164b1b7a1b671b74174ba617587b361526532b741637074baa8b38173a3b14351a051b741703175ba74ba71baa9b4a5b4a1b487b354b140b1b741
private theorem box19941_31_gram397_checked : box19941_31_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram396_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram397_run (by decide +kernel)

private def box19941_31_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram396_right.bind (run row19941Orientation.signs 3 0xba71b7a1a1b4))).map Grid.toRows)
private def box19941_31_gram398_run0 : Option (Grid 12) := box19941_31_gram398_run0Rows.map Grid.ofRows
private theorem box19941_31_gram398_run0_eq : (box19941_31_gram396_right.bind (run row19941Orientation.signs 3 0xba71b7a1a1b4)) = box19941_31_gram398_run0 := by decide +kernel

private theorem box19941_31_gram398_run : box19941_31_gram396_right.bind (run row19941Orientation.signs 3 0xba71b7a1a1b4) = box19941_31_gram398_run0 :=
  box19941_31_gram398_run0_eq

def box19941_31_gram398 : Tree 12 := .close 3 0xba71b7a1a1b4
private theorem box19941_31_gram398_checked : box19941_31_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram398_run (by decide +kernel)

def box19941_31_gram396 : Tree 12 := .split 13 0x6052653250b1b0736571703174ba71ba63b870b481b3b671b731 4 11 (86448839603442) box19941_31_gram397 box19941_31_gram398
private theorem box19941_31_gram396_checked : box19941_31_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram395_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram396_run box19941_31_gram396_left_eq box19941_31_gram396_right_eq box19941_31_gram397_checked box19941_31_gram398_checked

private def box19941_31_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram395_right.bind (run row19941Orientation.signs 11 0x6532657163206120605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_31_gram399_run0 : Option (Grid 12) := box19941_31_gram399_run0Rows.map Grid.ofRows
private theorem box19941_31_gram399_run0_eq : (box19941_31_gram395_right.bind (run row19941Orientation.signs 11 0x6532657163206120605250b16571b073708187b381b3)) = box19941_31_gram399_run0 := by decide +kernel

private theorem box19941_31_gram399_run : box19941_31_gram395_right.bind (run row19941Orientation.signs 11 0x6532657163206120605250b16571b073708187b381b3) = box19941_31_gram399_run0 :=
  box19941_31_gram399_run0_eq

private def box19941_31_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram399_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram399_left : Option (Grid 12) := box19941_31_gram399_leftRows.map Grid.ofRows
private theorem box19941_31_gram399_left_eq : splitChild? row19941Orientation.signs box19941_31_gram399_run0 0 0 4 11 (86448839603442) false = box19941_31_gram399_left := by decide +kernel

private def box19941_31_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram399_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram399_right : Option (Grid 12) := box19941_31_gram399_rightRows.map Grid.ofRows
private theorem box19941_31_gram399_right_eq : splitChild? row19941Orientation.signs box19941_31_gram399_run0 0 0 4 11 (86448839603442) true = box19941_31_gram399_right := by decide +kernel

private def box19941_31_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram399_left.bind (run row19941Orientation.signs 32 0xb6a1a6b061b0b640b630a63064306320321060b42153b6526052653243b1b671b25143b061b02150b73063205310a0b4605250b140b1b031b07364b1a3b1b671a051703171baa1b4))).map Grid.toRows)
private def box19941_31_gram400_run0 : Option (Grid 12) := box19941_31_gram400_run0Rows.map Grid.ofRows
private theorem box19941_31_gram400_run0_eq : (box19941_31_gram399_left.bind (run row19941Orientation.signs 32 0xb6a1a6b061b0b640b630a63064306320321060b42153b6526052653243b1b671b25143b061b02150b73063205310a0b4605250b140b1b031b07364b1a3b1b671a051703171baa1b4)) = box19941_31_gram400_run0 := by decide +kernel

private def box19941_31_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram400_run0.bind (run row19941Orientation.signs 4 0xb6a1a6b061b0b640))).map Grid.toRows)
private def box19941_31_gram400_run32 : Option (Grid 12) := box19941_31_gram400_run32Rows.map Grid.ofRows
private theorem box19941_31_gram400_run32_eq : (box19941_31_gram400_run0.bind (run row19941Orientation.signs 4 0xb6a1a6b061b0b640)) = box19941_31_gram400_run32 := by decide +kernel

private theorem box19941_31_gram400_run : box19941_31_gram399_left.bind (run row19941Orientation.signs 36 0xb6a1a6b061b0b640b630a63064306320321060b42153b6526052653243b1b671b25143b061b02150b73063205310a0b4605250b140b1b031b07364b1a3b1b671a051703171baa1b4) = box19941_31_gram400_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb6a1a6b061b0b640b630a63064306320321060b42153b6526052653243b1b671b25143b061b02150b73063205310a0b4605250b140b1b031b07364b1a3b1b671a051703171baa1b4 box19941_31_gram400_run0_eq (box19941_31_gram400_run32_eq)

def box19941_31_gram400 : Tree 12 := .close 36 0xb6a1a6b061b0b640b630a63064306320321060b42153b6526052653243b1b671b25143b061b02150b73063205310a0b4605250b140b1b031b07364b1a3b1b671a051703171baa1b4
private theorem box19941_31_gram400_checked : box19941_31_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram399_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram400_run (by decide +kernel)

private def box19941_31_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram399_right.bind (run row19941Orientation.signs 21 0x743143b04370b31074ba71b370b3b07340b1b7a1b741b031703174ba71bab073b741703174ba71baa1b4))).map Grid.toRows)
private def box19941_31_gram401_run0 : Option (Grid 12) := box19941_31_gram401_run0Rows.map Grid.ofRows
private theorem box19941_31_gram401_run0_eq : (box19941_31_gram399_right.bind (run row19941Orientation.signs 21 0x743143b04370b31074ba71b370b3b07340b1b7a1b741b031703174ba71bab073b741703174ba71baa1b4)) = box19941_31_gram401_run0 := by decide +kernel

private theorem box19941_31_gram401_run : box19941_31_gram399_right.bind (run row19941Orientation.signs 21 0x743143b04370b31074ba71b370b3b07340b1b7a1b741b031703174ba71bab073b741703174ba71baa1b4) = box19941_31_gram401_run0 :=
  box19941_31_gram401_run0_eq

def box19941_31_gram401 : Tree 12 := .close 21 0x743143b04370b31074ba71b370b3b07340b1b7a1b741b031703174ba71bab073b741703174ba71baa1b4
private theorem box19941_31_gram401_checked : box19941_31_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram399_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram401_run (by decide +kernel)

def box19941_31_gram399 : Tree 12 := .split 11 0x6532657163206120605250b16571b073708187b381b3 4 11 (86448839603442) box19941_31_gram400 box19941_31_gram401
private theorem box19941_31_gram399_checked : box19941_31_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram395_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram399_run box19941_31_gram399_left_eq box19941_31_gram399_right_eq box19941_31_gram400_checked box19941_31_gram401_checked

def box19941_31_gram395 : Tree 12 := .split 7 0x74ba71baa1b4b652b251b051b731 3 11 (-108857933793625) box19941_31_gram396 box19941_31_gram399
private theorem box19941_31_gram395_checked : box19941_31_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram394_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram395_run box19941_31_gram395_left_eq box19941_31_gram395_right_eq box19941_31_gram396_checked box19941_31_gram399_checked

private def box19941_31_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram394_right.bind (run row19941Orientation.signs 20 0x6532657163206120605250b16571b073703170b4b0737081435174ba71baa1b481b354b1b051b731))).map Grid.toRows)
private def box19941_31_gram402_run0 : Option (Grid 12) := box19941_31_gram402_run0Rows.map Grid.ofRows
private theorem box19941_31_gram402_run0_eq : (box19941_31_gram394_right.bind (run row19941Orientation.signs 20 0x6532657163206120605250b16571b073703170b4b0737081435174ba71baa1b481b354b1b051b731)) = box19941_31_gram402_run0 := by decide +kernel

private theorem box19941_31_gram402_run : box19941_31_gram394_right.bind (run row19941Orientation.signs 20 0x6532657163206120605250b16571b073703170b4b0737081435174ba71baa1b481b354b1b051b731) = box19941_31_gram402_run0 :=
  box19941_31_gram402_run0_eq

private def box19941_31_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram402_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram402_left : Option (Grid 12) := box19941_31_gram402_leftRows.map Grid.ofRows
private theorem box19941_31_gram402_left_eq : splitChild? row19941Orientation.signs box19941_31_gram402_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram402_left := by decide +kernel

private def box19941_31_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram402_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram402_right : Option (Grid 12) := box19941_31_gram402_rightRows.map Grid.ofRows
private theorem box19941_31_gram402_right_eq : splitChild? row19941Orientation.signs box19941_31_gram402_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram402_right := by decide +kernel

private def box19941_31_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram402_left.bind (run row19941Orientation.signs 13 0x90419174978191a4b974a974605250b174ba87b381b3b073b731))).map Grid.toRows)
private def box19941_31_gram403_run0 : Option (Grid 12) := box19941_31_gram403_run0Rows.map Grid.ofRows
private theorem box19941_31_gram403_run0_eq : (box19941_31_gram402_left.bind (run row19941Orientation.signs 13 0x90419174978191a4b974a974605250b174ba87b381b3b073b731)) = box19941_31_gram403_run0 := by decide +kernel

private theorem box19941_31_gram403_run : box19941_31_gram402_left.bind (run row19941Orientation.signs 13 0x90419174978191a4b974a974605250b174ba87b381b3b073b731) = box19941_31_gram403_run0 :=
  box19941_31_gram403_run0_eq

private def box19941_31_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram403_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram403_left : Option (Grid 12) := box19941_31_gram403_leftRows.map Grid.ofRows
private theorem box19941_31_gram403_left_eq : splitChild? row19941Orientation.signs box19941_31_gram403_run0 0 0 4 11 (86448839603442) false = box19941_31_gram403_left := by decide +kernel

private def box19941_31_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram403_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram403_right : Option (Grid 12) := box19941_31_gram403_rightRows.map Grid.ofRows
private theorem box19941_31_gram403_right_eq : splitChild? row19941Orientation.signs box19941_31_gram403_run0 0 0 4 11 (86448839603442) true = box19941_31_gram403_right := by decide +kernel

private def box19941_31_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram403_left.bind (run row19941Orientation.signs 32 0xb6a7b26561b460b4a67491746152653264b197819081b67163b8b6a761526532b67163b861b4a67491746152653264b19781b671612081738073a051703171ba63b8a1b443b140b1b671))).map Grid.toRows)
private def box19941_31_gram404_run0 : Option (Grid 12) := box19941_31_gram404_run0Rows.map Grid.ofRows
private theorem box19941_31_gram404_run0_eq : (box19941_31_gram403_left.bind (run row19941Orientation.signs 32 0xb6a7b26561b460b4a67491746152653264b197819081b67163b8b6a761526532b67163b861b4a67491746152653264b19781b671612081738073a051703171ba63b8a1b443b140b1b671)) = box19941_31_gram404_run0 := by decide +kernel

private def box19941_31_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram404_run0.bind (run row19941Orientation.signs 5 0xb6a7b26561b460b4a674))).map Grid.toRows)
private def box19941_31_gram404_run32 : Option (Grid 12) := box19941_31_gram404_run32Rows.map Grid.ofRows
private theorem box19941_31_gram404_run32_eq : (box19941_31_gram404_run0.bind (run row19941Orientation.signs 5 0xb6a7b26561b460b4a674)) = box19941_31_gram404_run32 := by decide +kernel

private theorem box19941_31_gram404_run : box19941_31_gram403_left.bind (run row19941Orientation.signs 37 0xb6a7b26561b460b4a67491746152653264b197819081b67163b8b6a761526532b67163b861b4a67491746152653264b19781b671612081738073a051703171ba63b8a1b443b140b1b671) = box19941_31_gram404_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb6a7b26561b460b4a67491746152653264b197819081b67163b8b6a761526532b67163b861b4a67491746152653264b19781b671612081738073a051703171ba63b8a1b443b140b1b671 box19941_31_gram404_run0_eq (box19941_31_gram404_run32_eq)

private def box19941_31_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram404_run32 0 0 1 11 (92051113150987) false).map Grid.toRows)
private def box19941_31_gram404_left : Option (Grid 12) := box19941_31_gram404_leftRows.map Grid.ofRows
private theorem box19941_31_gram404_left_eq : splitChild? row19941Orientation.signs box19941_31_gram404_run32 0 0 1 11 (92051113150987) false = box19941_31_gram404_left := by decide +kernel

private def box19941_31_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram404_run32 0 0 1 11 (92051113150987) true).map Grid.toRows)
private def box19941_31_gram404_right : Option (Grid 12) := box19941_31_gram404_rightRows.map Grid.ofRows
private theorem box19941_31_gram404_right_eq : splitChild? row19941Orientation.signs box19941_31_gram404_run32 0 0 1 11 (92051113150987) true = box19941_31_gram404_right := by decide +kernel

private def box19941_31_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram404_left.bind (run row19941Orientation.signs 32 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b192b1b7a18691b6719761b74142317031b980612074ba71bab6a786a74296b265a1b461b460b4a67487b39062605264b154b192b150b140b1b671b251b741b031))).map Grid.toRows)
private def box19941_31_gram405_run0 : Option (Grid 12) := box19941_31_gram405_run0Rows.map Grid.ofRows
private theorem box19941_31_gram405_run0_eq : (box19941_31_gram404_left.bind (run row19941Orientation.signs 32 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b192b1b7a18691b6719761b74142317031b980612074ba71bab6a786a74296b265a1b461b460b4a67487b39062605264b154b192b150b140b1b671b251b741b031)) = box19941_31_gram405_run0 := by decide +kernel

private def box19941_31_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram405_run0.bind (run row19941Orientation.signs 32 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b1))).map Grid.toRows)
private def box19941_31_gram405_run32 : Option (Grid 12) := box19941_31_gram405_run32Rows.map Grid.ofRows
private theorem box19941_31_gram405_run32_eq : (box19941_31_gram405_run0.bind (run row19941Orientation.signs 32 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b1)) = box19941_31_gram405_run32 := by decide +kernel

private def box19941_31_gram405_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram405_run32.bind (run row19941Orientation.signs 14 0xa910a096a674917490749062a971927174909180a9409740724074ba))).map Grid.toRows)
private def box19941_31_gram405_run64 : Option (Grid 12) := box19941_31_gram405_run64Rows.map Grid.ofRows
private theorem box19941_31_gram405_run64_eq : (box19941_31_gram405_run32.bind (run row19941Orientation.signs 14 0xa910a096a674917490749062a971927174909180a9409740724074ba)) = box19941_31_gram405_run64 := by decide +kernel

private theorem box19941_31_gram405_run : box19941_31_gram404_left.bind (run row19941Orientation.signs 78 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b192b1b7a18691b6719761b74142317031b980612074ba71bab6a786a74296b265a1b461b460b4a67487b39062605264b154b192b150b140b1b671b251b741b031) = box19941_31_gram405_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b192b1b7a18691b6719761b74142317031b980612074ba71bab6a786a74296b265a1b461b460b4a67487b39062605264b154b192b150b140b1b671b251b741b031 box19941_31_gram405_run0_eq (run_from_eq row19941Orientation.signs 32 14 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b1 box19941_31_gram405_run32_eq (box19941_31_gram405_run64_eq))

def box19941_31_gram405 : Tree 12 := .close 78 0xa910a096a674917490749062a971927174909180a9409740724074ba42966094a9749174907480737253906264b192b1b6719761a051b7417541b9806180b940723074bab6a7b26561b460949174907487b3817380739062a5b164b192b1b7a18691b6719761b74142317031b980612074ba71bab6a786a74296b265a1b461b460b4a67487b39062605264b154b192b150b140b1b671b251b741b031
private theorem box19941_31_gram405_checked : box19941_31_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram404_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram405_run (by decide +kernel)

private def box19941_31_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram404_right.bind (run row19941Orientation.signs 20 0xba31a36060a7a1b4a0b460b470b3a65360526532a5b1a3b163b153b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_31_gram406_run0 : Option (Grid 12) := box19941_31_gram406_run0Rows.map Grid.ofRows
private theorem box19941_31_gram406_run0_eq : (box19941_31_gram404_right.bind (run row19941Orientation.signs 20 0xba31a36060a7a1b4a0b460b470b3a65360526532a5b1a3b163b153b150b140b1b671b341b731b031)) = box19941_31_gram406_run0 := by decide +kernel

private theorem box19941_31_gram406_run : box19941_31_gram404_right.bind (run row19941Orientation.signs 20 0xba31a36060a7a1b4a0b460b470b3a65360526532a5b1a3b163b153b150b140b1b671b341b731b031) = box19941_31_gram406_run0 :=
  box19941_31_gram406_run0_eq

def box19941_31_gram406 : Tree 12 := .close 20 0xba31a36060a7a1b4a0b460b470b3a65360526532a5b1a3b163b153b150b140b1b671b341b731b031
private theorem box19941_31_gram406_checked : box19941_31_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram404_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram406_run (by decide +kernel)

def box19941_31_gram404 : Tree 12 := .split 37 0xb6a7b26561b460b4a67491746152653264b197819081b67163b8b6a761526532b67163b861b4a67491746152653264b19781b671612081738073a051703171ba63b8a1b443b140b1b671 1 11 (92051113150987) box19941_31_gram405 box19941_31_gram406
private theorem box19941_31_gram404_checked : box19941_31_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram403_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram404_run box19941_31_gram404_left_eq box19941_31_gram404_right_eq box19941_31_gram405_checked box19941_31_gram406_checked

private def box19941_31_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram403_right.bind (run row19941Orientation.signs 32 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741403174ba86a7b26597b461b460b4b974a8b387b3817364b1b7a1b6714371a051b741703174ba71baa3b7b6a7a9b4a5b4a1b4a67464b154b143b140b1b671b741))).map Grid.toRows)
private def box19941_31_gram407_run0 : Option (Grid 12) := box19941_31_gram407_run0Rows.map Grid.ofRows
private theorem box19941_31_gram407_run0_eq : (box19941_31_gram403_right.bind (run row19941Orientation.signs 32 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741403174ba86a7b26597b461b460b4b974a8b387b3817364b1b7a1b6714371a051b741703174ba71baa3b7b6a7a9b4a5b4a1b4a67464b154b143b140b1b671b741)) = box19941_31_gram407_run0 := by decide +kernel

private def box19941_31_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram407_run0.bind (run row19941Orientation.signs 23 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741))).map Grid.toRows)
private def box19941_31_gram407_run32 : Option (Grid 12) := box19941_31_gram407_run32Rows.map Grid.ofRows
private theorem box19941_31_gram407_run32_eq : (box19941_31_gram407_run0.bind (run row19941Orientation.signs 23 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741)) = box19941_31_gram407_run32 := by decide +kernel

private theorem box19941_31_gram407_run : box19941_31_gram403_right.bind (run row19941Orientation.signs 55 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741403174ba86a7b26597b461b460b4b974a8b387b3817364b1b7a1b6714371a051b741703174ba71baa3b7b6a7a9b4a5b4a1b4a67464b154b143b140b1b671b741) = box19941_31_gram407_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741403174ba86a7b26597b461b460b4b974a8b387b3817364b1b7a1b6714371a051b741703174ba71baa3b7b6a7a9b4a5b4a1b4a67464b154b143b140b1b671b741 box19941_31_gram407_run0_eq (box19941_31_gram407_run32_eq)

def box19941_31_gram407 : Tree 12 := .close 55 0xa096a6946094907464b1a971b671b74140316180974074bab6a764a7a674917490748073906292b190814371b741403174ba86a7b26597b461b460b4b974a8b387b3817364b1b7a1b6714371a051b741703174ba71baa3b7b6a7a9b4a5b4a1b4a67464b154b143b140b1b671b741
private theorem box19941_31_gram407_checked : box19941_31_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram403_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram407_run (by decide +kernel)

def box19941_31_gram403 : Tree 12 := .split 13 0x90419174978191a4b974a974605250b174ba87b381b3b073b731 4 11 (86448839603442) box19941_31_gram404 box19941_31_gram407
private theorem box19941_31_gram403_checked : box19941_31_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram402_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram403_run box19941_31_gram403_left_eq box19941_31_gram403_right_eq box19941_31_gram404_checked box19941_31_gram407_checked

private def box19941_31_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram402_right.bind (run row19941Orientation.signs 3 0x605250b1b073))).map Grid.toRows)
private def box19941_31_gram408_run0 : Option (Grid 12) := box19941_31_gram408_run0Rows.map Grid.ofRows
private theorem box19941_31_gram408_run0_eq : (box19941_31_gram402_right.bind (run row19941Orientation.signs 3 0x605250b1b073)) = box19941_31_gram408_run0 := by decide +kernel

private theorem box19941_31_gram408_run : box19941_31_gram402_right.bind (run row19941Orientation.signs 3 0x605250b1b073) = box19941_31_gram408_run0 :=
  box19941_31_gram408_run0_eq

private def box19941_31_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram408_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram408_left : Option (Grid 12) := box19941_31_gram408_leftRows.map Grid.ofRows
private theorem box19941_31_gram408_left_eq : splitChild? row19941Orientation.signs box19941_31_gram408_run0 0 0 4 11 (86448839603442) false = box19941_31_gram408_left := by decide +kernel

private def box19941_31_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram408_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram408_right : Option (Grid 12) := box19941_31_gram408_rightRows.map Grid.ofRows
private theorem box19941_31_gram408_right_eq : splitChild? row19941Orientation.signs box19941_31_gram408_run0 0 0 4 11 (86448839603442) true = box19941_31_gram408_right := by decide +kernel

private def box19941_31_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram408_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_31_gram409_run0 : Option (Grid 12) := box19941_31_gram409_run0Rows.map Grid.ofRows
private theorem box19941_31_gram409_run0_eq : (box19941_31_gram408_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_31_gram409_run0 := by decide +kernel

private theorem box19941_31_gram409_run : box19941_31_gram408_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_31_gram409_run0 :=
  box19941_31_gram409_run0_eq

private def box19941_31_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram409_run0 0 0 1 11 (92051113150987) false).map Grid.toRows)
private def box19941_31_gram409_left : Option (Grid 12) := box19941_31_gram409_leftRows.map Grid.ofRows
private theorem box19941_31_gram409_left_eq : splitChild? row19941Orientation.signs box19941_31_gram409_run0 0 0 1 11 (92051113150987) false = box19941_31_gram409_left := by decide +kernel

private def box19941_31_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram409_run0 0 0 1 11 (92051113150987) true).map Grid.toRows)
private def box19941_31_gram409_right : Option (Grid 12) := box19941_31_gram409_rightRows.map Grid.ofRows
private theorem box19941_31_gram409_right_eq : splitChild? row19941Orientation.signs box19941_31_gram409_run0 0 0 1 11 (92051113150987) true = box19941_31_gram409_right := by decide +kernel

private def box19941_31_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram409_left.bind (run row19941Orientation.signs 12 0xb6a7a65361526532a5b1a341632071baa1b4605250b1b051))).map Grid.toRows)
private def box19941_31_gram410_run0 : Option (Grid 12) := box19941_31_gram410_run0Rows.map Grid.ofRows
private theorem box19941_31_gram410_run0_eq : (box19941_31_gram409_left.bind (run row19941Orientation.signs 12 0xb6a7a65361526532a5b1a341632071baa1b4605250b1b051)) = box19941_31_gram410_run0 := by decide +kernel

private theorem box19941_31_gram410_run : box19941_31_gram409_left.bind (run row19941Orientation.signs 12 0xb6a7a65361526532a5b1a341632071baa1b4605250b1b051) = box19941_31_gram410_run0 :=
  box19941_31_gram410_run0_eq

private def box19941_31_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram410_run0 0 0 3 11 (-103255660246080) false).map Grid.toRows)
private def box19941_31_gram410_left : Option (Grid 12) := box19941_31_gram410_leftRows.map Grid.ofRows
private theorem box19941_31_gram410_left_eq : splitChild? row19941Orientation.signs box19941_31_gram410_run0 0 0 3 11 (-103255660246080) false = box19941_31_gram410_left := by decide +kernel

private def box19941_31_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram410_run0 0 0 3 11 (-103255660246080) true).map Grid.toRows)
private def box19941_31_gram410_right : Option (Grid 12) := box19941_31_gram410_rightRows.map Grid.ofRows
private theorem box19941_31_gram410_right_eq : splitChild? row19941Orientation.signs box19941_31_gram410_run0 0 0 3 11 (-103255660246080) true = box19941_31_gram410_right := by decide +kernel

private def box19941_31_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram410_left.bind (run row19941Orientation.signs 32 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b9749174807364b19781b671b741618074bab6a786a7918487b3a6536532b7a1b74174baa051b74184b0632074ba8073605250b140b1b74174baa8b387b381b3b073a3b1b731))).map Grid.toRows)
private def box19941_31_gram411_run0 : Option (Grid 12) := box19941_31_gram411_run0Rows.map Grid.ofRows
private theorem box19941_31_gram411_run0_eq : (box19941_31_gram410_left.bind (run row19941Orientation.signs 32 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b9749174807364b19781b671b741618074bab6a786a7918487b3a6536532b7a1b74174baa051b74184b0632074ba8073605250b140b1b74174baa8b387b381b3b073a3b1b731)) = box19941_31_gram411_run0 := by decide +kernel

private def box19941_31_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram411_run0.bind (run row19941Orientation.signs 31 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b97491748073))).map Grid.toRows)
private def box19941_31_gram411_run32 : Option (Grid 12) := box19941_31_gram411_run32Rows.map Grid.ofRows
private theorem box19941_31_gram411_run32_eq : (box19941_31_gram411_run0.bind (run row19941Orientation.signs 31 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b97491748073)) = box19941_31_gram411_run32 := by decide +kernel

private theorem box19941_31_gram411_run : box19941_31_gram410_left.bind (run row19941Orientation.signs 63 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b9749174807364b19781b671b741618074bab6a786a7918487b3a6536532b7a1b74174baa051b74184b0632074ba8073605250b140b1b74174baa8b387b381b3b073a3b1b731) = box19941_31_gram411_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b9749174807364b19781b671b741618074bab6a786a7918487b3a6536532b7a1b74174baa051b74184b0632074ba8073605250b140b1b74174baa8b387b381b3b073a3b1b731 box19941_31_gram411_run0_eq (box19941_31_gram411_run32_eq)

def box19941_31_gram411 : Tree 12 := .close 63 0xa97191b07190b980a9409740a0967094a974a67491749074a964b063906264b192b1b6a19761b251904163b06180b63074bab26561b460b4b9749174807364b19781b671b741618074bab6a786a7918487b3a6536532b7a1b74174baa051b74184b0632074ba8073605250b140b1b74174baa8b387b381b3b073a3b1b731
private theorem box19941_31_gram411_checked : box19941_31_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram410_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram411_run (by decide +kernel)

private def box19941_31_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram410_right.bind (run row19941Orientation.signs 14 0xb460b6306320b6a760b4b7a3605264b1a3b150b140b1b671b031b730))).map Grid.toRows)
private def box19941_31_gram412_run0 : Option (Grid 12) := box19941_31_gram412_run0Rows.map Grid.ofRows
private theorem box19941_31_gram412_run0_eq : (box19941_31_gram410_right.bind (run row19941Orientation.signs 14 0xb460b6306320b6a760b4b7a3605264b1a3b150b140b1b671b031b730)) = box19941_31_gram412_run0 := by decide +kernel

private theorem box19941_31_gram412_run : box19941_31_gram410_right.bind (run row19941Orientation.signs 14 0xb460b6306320b6a760b4b7a3605264b1a3b150b140b1b671b031b730) = box19941_31_gram412_run0 :=
  box19941_31_gram412_run0_eq

def box19941_31_gram412 : Tree 12 := .close 14 0xb460b6306320b6a760b4b7a3605264b1a3b150b140b1b671b031b730
private theorem box19941_31_gram412_checked : box19941_31_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram410_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram412_run (by decide +kernel)

def box19941_31_gram410 : Tree 12 := .split 12 0xb6a7a65361526532a5b1a341632071baa1b4605250b1b051 3 11 (-103255660246080) box19941_31_gram411 box19941_31_gram412
private theorem box19941_31_gram410_checked : box19941_31_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram409_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram410_run box19941_31_gram410_left_eq box19941_31_gram410_right_eq box19941_31_gram411_checked box19941_31_gram412_checked

private def box19941_31_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram409_right.bind (run row19941Orientation.signs 20 0xb6a784b08073a653215361526532a5b1a3b15341632071baa1b487b3605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_31_gram413_run0 : Option (Grid 12) := box19941_31_gram413_run0Rows.map Grid.ofRows
private theorem box19941_31_gram413_run0_eq : (box19941_31_gram409_right.bind (run row19941Orientation.signs 20 0xb6a784b08073a653215361526532a5b1a3b15341632071baa1b487b3605254b150b140b1b051b731)) = box19941_31_gram413_run0 := by decide +kernel

private theorem box19941_31_gram413_run : box19941_31_gram409_right.bind (run row19941Orientation.signs 20 0xb6a784b08073a653215361526532a5b1a3b15341632071baa1b487b3605254b150b140b1b051b731) = box19941_31_gram413_run0 :=
  box19941_31_gram413_run0_eq

private def box19941_31_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram413_run0 0 0 3 11 (-103255660246080) false).map Grid.toRows)
private def box19941_31_gram413_left : Option (Grid 12) := box19941_31_gram413_leftRows.map Grid.ofRows
private theorem box19941_31_gram413_left_eq : splitChild? row19941Orientation.signs box19941_31_gram413_run0 0 0 3 11 (-103255660246080) false = box19941_31_gram413_left := by decide +kernel

private def box19941_31_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram413_run0 0 0 3 11 (-103255660246080) true).map Grid.toRows)
private def box19941_31_gram413_right : Option (Grid 12) := box19941_31_gram413_rightRows.map Grid.ofRows
private theorem box19941_31_gram413_right_eq : splitChild? row19941Orientation.signs box19941_31_gram413_run0 0 0 3 11 (-103255660246080) true = box19941_31_gram413_right := by decide +kernel

private def box19941_31_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram413_left.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a67491748173807321536052653264b150b19781b671534190416120321074ba43ba63b8b6a786a761b460b49184b974a8b387b381b3b07364b1a3b1b7a1b671b731))).map Grid.toRows)
private def box19941_31_gram414_run0 : Option (Grid 12) := box19941_31_gram414_run0Rows.map Grid.ofRows
private theorem box19941_31_gram414_run0_eq : (box19941_31_gram413_left.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a67491748173807321536052653264b150b19781b671534190416120321074ba43ba63b8b6a786a761b460b49184b974a8b387b381b3b07364b1a3b1b7a1b671b731)) = box19941_31_gram414_run0 := by decide +kernel

private def box19941_31_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram414_run0.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a674))).map Grid.toRows)
private def box19941_31_gram414_run32 : Option (Grid 12) := box19941_31_gram414_run32Rows.map Grid.ofRows
private theorem box19941_31_gram414_run32_eq : (box19941_31_gram414_run0.bind (run row19941Orientation.signs 32 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a674)) = box19941_31_gram414_run32 := by decide +kernel

private def box19941_31_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram414_run32.bind (run row19941Orientation.signs 16 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a653))).map Grid.toRows)
private def box19941_31_gram414_run64 : Option (Grid 12) := box19941_31_gram414_run64Rows.map Grid.ofRows
private theorem box19941_31_gram414_run64_eq : (box19941_31_gram414_run32.bind (run row19941Orientation.signs 16 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a653)) = box19941_31_gram414_run64 := by decide +kernel

private theorem box19941_31_gram414_run : box19941_31_gram413_left.bind (run row19941Orientation.signs 80 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a67491748173807321536052653264b150b19781b671534190416120321074ba43ba63b8b6a786a761b460b49184b974a8b387b381b3b07364b1a3b1b7a1b671b731) = box19941_31_gram414_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a67491748173807321536052653264b150b19781b671534190416120321074ba43ba63b8b6a786a761b460b49184b974a8b387b381b3b07364b1a3b1b7a1b671b731 box19941_31_gram414_run0_eq (run_from_eq row19941Orientation.signs 32 16 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a674 box19941_31_gram414_run32_eq (box19941_31_gram414_run64_eq))

def box19941_31_gram414 : Tree 12 := .close 80 0xb65353626532b6a15341321043ba219663a561a5a675a36561b49174b653a6535362653264b192b1b6a1976163b0b9806180b6302130321021b561b4917460b3b253906264b192b186916381b6719761618021303210b6a7b26575b461b4a67491748173807321536052653264b150b19781b671534190416120321074ba43ba63b8b6a786a761b460b49184b974a8b387b381b3b07364b1a3b1b7a1b671b731
private theorem box19941_31_gram414_checked : box19941_31_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram413_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram414_run (by decide +kernel)

private def box19941_31_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram413_right.bind (run row19941Orientation.signs 28 0xa043a362a2b1435163b0213063203210b6a7a27621b572b3a653b25372535362b632653221306320321021b5b253b671534143bab073b251))).map Grid.toRows)
private def box19941_31_gram415_run0 : Option (Grid 12) := box19941_31_gram415_run0Rows.map Grid.ofRows
private theorem box19941_31_gram415_run0_eq : (box19941_31_gram413_right.bind (run row19941Orientation.signs 28 0xa043a362a2b1435163b0213063203210b6a7a27621b572b3a653b25372535362b632653221306320321021b5b253b671534143bab073b251)) = box19941_31_gram415_run0 := by decide +kernel

private theorem box19941_31_gram415_run : box19941_31_gram413_right.bind (run row19941Orientation.signs 28 0xa043a362a2b1435163b0213063203210b6a7a27621b572b3a653b25372535362b632653221306320321021b5b253b671534143bab073b251) = box19941_31_gram415_run0 :=
  box19941_31_gram415_run0_eq

def box19941_31_gram415 : Tree 12 := .close 28 0xa043a362a2b1435163b0213063203210b6a7a27621b572b3a653b25372535362b632653221306320321021b5b253b671534143bab073b251
private theorem box19941_31_gram415_checked : box19941_31_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram413_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram415_run (by decide +kernel)

def box19941_31_gram413 : Tree 12 := .split 20 0xb6a784b08073a653215361526532a5b1a3b15341632071baa1b487b3605254b150b140b1b051b731 3 11 (-103255660246080) box19941_31_gram414 box19941_31_gram415
private theorem box19941_31_gram413_checked : box19941_31_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram409_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram413_run box19941_31_gram413_left_eq box19941_31_gram413_right_eq box19941_31_gram414_checked box19941_31_gram415_checked

def box19941_31_gram409 : Tree 12 := .split 1 0x43ba 1 11 (92051113150987) box19941_31_gram410 box19941_31_gram413
private theorem box19941_31_gram409_checked : box19941_31_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram408_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram409_run box19941_31_gram409_left_eq box19941_31_gram409_right_eq box19941_31_gram410_checked box19941_31_gram413_checked

private def box19941_31_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram408_right.bind (run row19941Orientation.signs 32 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a79375617597b475b495a4b974a974a6749174a8b387b3978381738073b6714371b74174ba93b891a4b974a97487b364b1b7a1b671a051b741a34174ba71baa9b4a5b4a1b4))).map Grid.toRows)
private def box19941_31_gram416_run0 : Option (Grid 12) := box19941_31_gram416_run0Rows.map Grid.ofRows
private theorem box19941_31_gram416_run0_eq : (box19941_31_gram408_right.bind (run row19941Orientation.signs 32 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a79375617597b475b495a4b974a974a6749174a8b387b3978381738073b6714371b74174ba93b891a4b974a97487b364b1b7a1b671a051b741a34174ba71baa9b4a5b4a1b4)) = box19941_31_gram416_run0 := by decide +kernel

private def box19941_31_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram416_run0.bind (run row19941Orientation.signs 19 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a793756175))).map Grid.toRows)
private def box19941_31_gram416_run32 : Option (Grid 12) := box19941_31_gram416_run32Rows.map Grid.ofRows
private theorem box19941_31_gram416_run32_eq : (box19941_31_gram416_run0.bind (run row19941Orientation.signs 19 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a793756175)) = box19941_31_gram416_run32 := by decide +kernel

private theorem box19941_31_gram416_run : box19941_31_gram408_right.bind (run row19941Orientation.signs 51 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a79375617597b475b495a4b974a974a6749174a8b387b3978381738073b6714371b74174ba93b891a4b974a97487b364b1b7a1b671a051b741a34174ba71baa9b4a5b4a1b4) = box19941_31_gram416_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a79375617597b475b495a4b974a974a6749174a8b387b3978381738073b6714371b74174ba93b891a4b974a97487b364b1b7a1b671a051b741a34174ba71baa9b4a5b4a1b4 box19941_31_gram416_run0_eq (box19941_31_gram416_run32_eq)

def box19941_31_gram416 : Tree 12 := .close 51 0x40baa09660b4a6749074978364b1a97190314031618074ba61b993b8b6a786a764a79375617597b475b495a4b974a974a6749174a8b387b3978381738073b6714371b74174ba93b891a4b974a97487b364b1b7a1b671a051b741a34174ba71baa9b4a5b4a1b4
private theorem box19941_31_gram416_checked : box19941_31_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram408_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram416_run (by decide +kernel)

def box19941_31_gram408 : Tree 12 := .split 3 0x605250b1b073 4 11 (86448839603442) box19941_31_gram409 box19941_31_gram416
private theorem box19941_31_gram408_checked : box19941_31_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram402_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram408_run box19941_31_gram408_left_eq box19941_31_gram408_right_eq box19941_31_gram409_checked box19941_31_gram416_checked

def box19941_31_gram402 : Tree 12 := .split 20 0x6532657163206120605250b16571b073703170b4b0737081435174ba71baa1b481b354b1b051b731 3 11 (-108857933793625) box19941_31_gram403 box19941_31_gram408
private theorem box19941_31_gram402_checked : box19941_31_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram394_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram402_run box19941_31_gram402_left_eq box19941_31_gram402_right_eq box19941_31_gram403_checked box19941_31_gram408_checked

def box19941_31_gram394 : Tree 12 := .split 0 0x0 1 11 (86448839603442) box19941_31_gram395 box19941_31_gram402
private theorem box19941_31_gram394_checked : box19941_31_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram393_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram394_run box19941_31_gram394_left_eq box19941_31_gram394_right_eq box19941_31_gram395_checked box19941_31_gram402_checked

private def box19941_31_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram393_right.bind (run row19941Orientation.signs 32 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152653264b1b671b471b74174ba63b8b6a764a7617597b475b4a6746152653264b1b6716571b741754174ba63b8b7a1b671b74174ba71bab74174ba71baa1b454b1))).map Grid.toRows)
private def box19941_31_gram417_run0 : Option (Grid 12) := box19941_31_gram417_run0Rows.map Grid.ofRows
private theorem box19941_31_gram417_run0_eq : (box19941_31_gram393_right.bind (run row19941Orientation.signs 32 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152653264b1b671b471b74174ba63b8b6a764a7617597b475b4a6746152653264b1b6716571b741754174ba63b8b7a1b671b74174ba71bab74174ba71baa1b454b1)) = box19941_31_gram417_run0 := by decide +kernel

private def box19941_31_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram417_run0.bind (run row19941Orientation.signs 11 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152))).map Grid.toRows)
private def box19941_31_gram417_run32 : Option (Grid 12) := box19941_31_gram417_run32Rows.map Grid.ofRows
private theorem box19941_31_gram417_run32_eq : (box19941_31_gram417_run0.bind (run row19941Orientation.signs 11 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152)) = box19941_31_gram417_run32 := by decide +kernel

private theorem box19941_31_gram417_run : box19941_31_gram393_right.bind (run row19941Orientation.signs 43 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152653264b1b671b471b74174ba63b8b6a764a7617597b475b4a6746152653264b1b6716571b741754174ba63b8b7a1b671b74174ba71bab74174ba71baa1b454b1) = box19941_31_gram417_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152653264b1b671b471b74174ba63b8b6a764a7617597b475b4a6746152653264b1b6716571b741754174ba63b8b7a1b671b74174ba71bab74174ba71baa1b454b1 box19941_31_gram417_run0_eq (box19941_31_gram417_run32_eq)

def box19941_31_gram417 : Tree 12 := .close 43 0xa96161b9b6a761a7a9b4a1b4b974a974a67491746152653264b1b671b471b74174ba63b8b6a764a7617597b475b4a6746152653264b1b6716571b741754174ba63b8b7a1b671b74174ba71bab74174ba71baa1b454b1
private theorem box19941_31_gram417_checked : box19941_31_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram417_run (by decide +kernel)

def box19941_31_gram393 : Tree 12 := .split 1 0xb731 4 11 (97653386698533) box19941_31_gram394 box19941_31_gram417
theorem box19941_31_gram393_checked : box19941_31_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram392_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram393_run box19941_31_gram393_left_eq box19941_31_gram393_right_eq box19941_31_gram394_checked box19941_31_gram417_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
