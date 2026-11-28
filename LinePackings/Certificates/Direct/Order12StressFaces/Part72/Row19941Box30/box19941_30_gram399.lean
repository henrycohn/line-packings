module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram399_run : box19941_30_gram398_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram398_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram398_left

private def box19941_30_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram398_left 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram399_left : Option (Grid 12) := box19941_30_gram399_leftRows.map Grid.ofRows
private theorem box19941_30_gram399_left_eq : splitChild? row19941Orientation.signs box19941_30_gram398_left 0 0 3 11 (-97240534856991) false = box19941_30_gram399_left := by decide +kernel

private def box19941_30_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram398_left 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram399_right : Option (Grid 12) := box19941_30_gram399_rightRows.map Grid.ofRows
private theorem box19941_30_gram399_right_eq : splitChild? row19941Orientation.signs box19941_30_gram398_left 0 0 3 11 (-97240534856991) true = box19941_30_gram399_right := by decide +kernel

private theorem box19941_30_gram400_run : box19941_30_gram399_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram399_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram399_left

private def box19941_30_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram399_left 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram400_left : Option (Grid 12) := box19941_30_gram400_leftRows.map Grid.ofRows
private theorem box19941_30_gram400_left_eq : splitChild? row19941Orientation.signs box19941_30_gram399_left 0 0 1 11 (86013174373092) false = box19941_30_gram400_left := by decide +kernel

private def box19941_30_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram399_left 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram400_right : Option (Grid 12) := box19941_30_gram400_rightRows.map Grid.ofRows
private theorem box19941_30_gram400_right_eq : splitChild? row19941Orientation.signs box19941_30_gram399_left 0 0 1 11 (86013174373092) true = box19941_30_gram400_right := by decide +kernel

private def box19941_30_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram400_left.bind (run row19941Orientation.signs 8 0x75baa5b174baa1b4b652b251b051b731))).map Grid.toRows)
private def box19941_30_gram401_run0 : Option (Grid 12) := box19941_30_gram401_run0Rows.map Grid.ofRows
private theorem box19941_30_gram401_run0_eq : (box19941_30_gram400_left.bind (run row19941Orientation.signs 8 0x75baa5b174baa1b4b652b251b051b731)) = box19941_30_gram401_run0 := by decide +kernel

private theorem box19941_30_gram401_run : box19941_30_gram400_left.bind (run row19941Orientation.signs 8 0x75baa5b174baa1b4b652b251b051b731) = box19941_30_gram401_run0 :=
  box19941_30_gram401_run0_eq

private def box19941_30_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram401_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram401_left : Option (Grid 12) := box19941_30_gram401_leftRows.map Grid.ofRows
private theorem box19941_30_gram401_left_eq : splitChild? row19941Orientation.signs box19941_30_gram401_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram401_left := by decide +kernel

private def box19941_30_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram401_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram401_right : Option (Grid 12) := box19941_30_gram401_rightRows.map Grid.ofRows
private theorem box19941_30_gram401_right_eq : splitChild? row19941Orientation.signs box19941_30_gram401_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram401_right := by decide +kernel

private def box19941_30_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram401_left.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab74174bab74174ba617561526532b741632074ba6052653250b140b1b74174ba63b88173b073b6716571b741703175ba74ba71ba70b487b381b3b731))).map Grid.toRows)
private def box19941_30_gram402_run0 : Option (Grid 12) := box19941_30_gram402_run0Rows.map Grid.ofRows
private theorem box19941_30_gram402_run0_eq : (box19941_30_gram401_left.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab74174bab74174ba617561526532b741632074ba6052653250b140b1b74174ba63b88173b073b6716571b741703175ba74ba71ba70b487b381b3b731)) = box19941_30_gram402_run0 := by decide +kernel

private def box19941_30_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram402_run0.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671))).map Grid.toRows)
private def box19941_30_gram402_run32 : Option (Grid 12) := box19941_30_gram402_run32Rows.map Grid.ofRows
private theorem box19941_30_gram402_run32_eq : (box19941_30_gram402_run0.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671)) = box19941_30_gram402_run32 := by decide +kernel

private def box19941_30_gram402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram402_run32.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b4))).map Grid.toRows)
private def box19941_30_gram402_run64 : Option (Grid 12) := box19941_30_gram402_run64Rows.map Grid.ofRows
private theorem box19941_30_gram402_run64_eq : (box19941_30_gram402_run32.bind (run row19941Orientation.signs 32 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b4)) = box19941_30_gram402_run64 := by decide +kernel

private def box19941_30_gram402_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram402_run64.bind (run row19941Orientation.signs 2 0x74baa076))).map Grid.toRows)
private def box19941_30_gram402_run96 : Option (Grid 12) := box19941_30_gram402_run96Rows.map Grid.ofRows
private theorem box19941_30_gram402_run96_eq : (box19941_30_gram402_run64.bind (run row19941Orientation.signs 2 0x74baa076)) = box19941_30_gram402_run96 := by decide +kernel

private theorem box19941_30_gram402_run : box19941_30_gram401_left.bind (run row19941Orientation.signs 98 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab74174bab74174ba617561526532b741632074ba6052653250b140b1b74174ba63b88173b073b6716571b741703175ba74ba71ba70b487b381b3b731) = box19941_30_gram402_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab74174bab74174ba617561526532b741632074ba6052653250b140b1b74174ba63b88173b073b6716571b741703175ba74ba71ba70b487b381b3b731 box19941_30_gram402_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671 box19941_30_gram402_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b4 box19941_30_gram402_run64_eq (box19941_30_gram402_run96_eq)))

private def box19941_30_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram402_run96 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram402_left : Option (Grid 12) := box19941_30_gram402_leftRows.map Grid.ofRows
private theorem box19941_30_gram402_left_eq : splitChild? row19941Orientation.signs box19941_30_gram402_run96 0 0 4 11 (86013174373092) false = box19941_30_gram402_left := by decide +kernel

private def box19941_30_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram402_run96 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram402_right : Option (Grid 12) := box19941_30_gram402_rightRows.map Grid.ofRows
private theorem box19941_30_gram402_right_eq : splitChild? row19941Orientation.signs box19941_30_gram402_run96 0 0 4 11 (86013174373092) true = box19941_30_gram402_right := by decide +kernel

private def box19941_30_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram402_left.bind (run row19941Orientation.signs 17 0x10baa096a076a9b4a1b4a674907440b1b091b981a081a97174906490819091809740))).map Grid.toRows)
private def box19941_30_gram403_run0 : Option (Grid 12) := box19941_30_gram403_run0Rows.map Grid.ofRows
private theorem box19941_30_gram403_run0_eq : (box19941_30_gram402_left.bind (run row19941Orientation.signs 17 0x10baa096a076a9b4a1b4a674907440b1b091b981a081a97174906490819091809740)) = box19941_30_gram403_run0 := by decide +kernel

private theorem box19941_30_gram403_run : box19941_30_gram402_left.bind (run row19941Orientation.signs 17 0x10baa096a076a9b4a1b4a674907440b1b091b981a081a97174906490819091809740) = box19941_30_gram403_run0 :=
  box19941_30_gram403_run0_eq

def box19941_30_gram403 : Tree 12 := .close 17 0x10baa096a076a9b4a1b4a674907440b1b091b981a081a97174906490819091809740
private theorem box19941_30_gram403_checked : box19941_30_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram402_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram403_run (by decide +kernel)

private def box19941_30_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram402_right.bind (run row19941Orientation.signs 9 0x60a7a0b47094609440b1b091b98181909740))).map Grid.toRows)
private def box19941_30_gram404_run0 : Option (Grid 12) := box19941_30_gram404_run0Rows.map Grid.ofRows
private theorem box19941_30_gram404_run0_eq : (box19941_30_gram402_right.bind (run row19941Orientation.signs 9 0x60a7a0b47094609440b1b091b98181909740)) = box19941_30_gram404_run0 := by decide +kernel

private theorem box19941_30_gram404_run : box19941_30_gram402_right.bind (run row19941Orientation.signs 9 0x60a7a0b47094609440b1b091b98181909740) = box19941_30_gram404_run0 :=
  box19941_30_gram404_run0_eq

def box19941_30_gram404 : Tree 12 := .close 9 0x60a7a0b47094609440b1b091b98181909740
private theorem box19941_30_gram404_checked : box19941_30_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram402_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram404_run (by decide +kernel)

def box19941_30_gram402 : Tree 12 := .split 98 0x74baa0767094917490748073906292b1b741b980974074bab265609491749074a8b387b380739062653292b19081b6719761b741904161b074ba63b8a3b7b6a7b26561b460b4b974a674917487b3b671b74164b061b074bab6a797b491a4a974a67464b1b671b74174bab6a761b4a67464b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab74174bab74174ba617561526532b741632074ba6052653250b140b1b74174ba63b88173b073b6716571b741703175ba74ba71ba70b487b381b3b731 4 11 (86013174373092) box19941_30_gram403 box19941_30_gram404
private theorem box19941_30_gram402_checked : box19941_30_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram401_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram402_run box19941_30_gram402_left_eq box19941_30_gram402_right_eq box19941_30_gram403_checked box19941_30_gram404_checked

private theorem box19941_30_gram405_run : box19941_30_gram401_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram401_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram401_right

private def box19941_30_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram401_right 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram405_left : Option (Grid 12) := box19941_30_gram405_leftRows.map Grid.ofRows
private theorem box19941_30_gram405_left_eq : splitChild? row19941Orientation.signs box19941_30_gram401_right 0 0 4 11 (86013174373092) false = box19941_30_gram405_left := by decide +kernel

private def box19941_30_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram401_right 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram405_right : Option (Grid 12) := box19941_30_gram405_rightRows.map Grid.ofRows
private theorem box19941_30_gram405_right_eq : splitChild? row19941Orientation.signs box19941_30_gram401_right 0 0 4 11 (86013174373092) true = box19941_30_gram405_right := by decide +kernel

private def box19941_30_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram405_left.bind (run row19941Orientation.signs 23 0x71bab1a7b7a4745353b143b1753143b0b7307530531074ba71ba50b140b1b031b730b073703171baa1b470b454b1))).map Grid.toRows)
private def box19941_30_gram406_run0 : Option (Grid 12) := box19941_30_gram406_run0Rows.map Grid.ofRows
private theorem box19941_30_gram406_run0_eq : (box19941_30_gram405_left.bind (run row19941Orientation.signs 23 0x71bab1a7b7a4745353b143b1753143b0b7307530531074ba71ba50b140b1b031b730b073703171baa1b470b454b1)) = box19941_30_gram406_run0 := by decide +kernel

private theorem box19941_30_gram406_run : box19941_30_gram405_left.bind (run row19941Orientation.signs 23 0x71bab1a7b7a4745353b143b1753143b0b7307530531074ba71ba50b140b1b031b730b073703171baa1b470b454b1) = box19941_30_gram406_run0 :=
  box19941_30_gram406_run0_eq

def box19941_30_gram406 : Tree 12 := .close 23 0x71bab1a7b7a4745353b143b1753143b0b7307530531074ba71ba50b140b1b031b730b073703171baa1b470b454b1
private theorem box19941_30_gram406_checked : box19941_30_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram405_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram406_run (by decide +kernel)

private def box19941_30_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram405_right.bind (run row19941Orientation.signs 15 0xb073b7a1b0317031b73071bab073b741703174ba71baa1b470b4b75454b1))).map Grid.toRows)
private def box19941_30_gram407_run0 : Option (Grid 12) := box19941_30_gram407_run0Rows.map Grid.ofRows
private theorem box19941_30_gram407_run0_eq : (box19941_30_gram405_right.bind (run row19941Orientation.signs 15 0xb073b7a1b0317031b73071bab073b741703174ba71baa1b470b4b75454b1)) = box19941_30_gram407_run0 := by decide +kernel

private theorem box19941_30_gram407_run : box19941_30_gram405_right.bind (run row19941Orientation.signs 15 0xb073b7a1b0317031b73071bab073b741703174ba71baa1b470b4b75454b1) = box19941_30_gram407_run0 :=
  box19941_30_gram407_run0_eq

def box19941_30_gram407 : Tree 12 := .close 15 0xb073b7a1b0317031b73071bab073b741703174ba71baa1b470b4b75454b1
private theorem box19941_30_gram407_checked : box19941_30_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram405_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram407_run (by decide +kernel)

def box19941_30_gram405 : Tree 12 := .split 0 0x0 4 11 (86013174373092) box19941_30_gram406 box19941_30_gram407
private theorem box19941_30_gram405_checked : box19941_30_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram401_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram405_run box19941_30_gram405_left_eq box19941_30_gram405_right_eq box19941_30_gram406_checked box19941_30_gram407_checked

def box19941_30_gram401 : Tree 12 := .split 8 0x75baa5b174baa1b4b652b251b051b731 3 11 (-108467895340889) box19941_30_gram402 box19941_30_gram405
private theorem box19941_30_gram401_checked : box19941_30_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram400_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram401_run box19941_30_gram401_left_eq box19941_30_gram401_right_eq box19941_30_gram402_checked box19941_30_gram405_checked

private def box19941_30_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram400_right.bind (run row19941Orientation.signs 23 0x6532657163206120605250b16571b073703170b4b0737081435175ba74ba71baa5b4a1b481b354b1b251b051b731))).map Grid.toRows)
private def box19941_30_gram408_run0 : Option (Grid 12) := box19941_30_gram408_run0Rows.map Grid.ofRows
private theorem box19941_30_gram408_run0_eq : (box19941_30_gram400_right.bind (run row19941Orientation.signs 23 0x6532657163206120605250b16571b073703170b4b0737081435175ba74ba71baa5b4a1b481b354b1b251b051b731)) = box19941_30_gram408_run0 := by decide +kernel

private theorem box19941_30_gram408_run : box19941_30_gram400_right.bind (run row19941Orientation.signs 23 0x6532657163206120605250b16571b073703170b4b0737081435175ba74ba71baa5b4a1b481b354b1b251b051b731) = box19941_30_gram408_run0 :=
  box19941_30_gram408_run0_eq

private def box19941_30_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram408_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
private def box19941_30_gram408_left : Option (Grid 12) := box19941_30_gram408_leftRows.map Grid.ofRows
private theorem box19941_30_gram408_left_eq : splitChild? row19941Orientation.signs box19941_30_gram408_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram408_left := by decide +kernel

private def box19941_30_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram408_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
private def box19941_30_gram408_right : Option (Grid 12) := box19941_30_gram408_rightRows.map Grid.ofRows
private theorem box19941_30_gram408_right_eq : splitChild? row19941Orientation.signs box19941_30_gram408_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram408_right := by decide +kernel

private def box19941_30_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram408_left.bind (run row19941Orientation.signs 18 0x6120b6a7617575b491a4a974a6536052653250b174ba63b887b381b3b073a3b1b671b731))).map Grid.toRows)
private def box19941_30_gram409_run0 : Option (Grid 12) := box19941_30_gram409_run0Rows.map Grid.ofRows
private theorem box19941_30_gram409_run0_eq : (box19941_30_gram408_left.bind (run row19941Orientation.signs 18 0x6120b6a7617575b491a4a974a6536052653250b174ba63b887b381b3b073a3b1b671b731)) = box19941_30_gram409_run0 := by decide +kernel

private theorem box19941_30_gram409_run : box19941_30_gram408_left.bind (run row19941Orientation.signs 18 0x6120b6a7617575b491a4a974a6536052653250b174ba63b887b381b3b073a3b1b671b731) = box19941_30_gram409_run0 :=
  box19941_30_gram409_run0_eq

private def box19941_30_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram409_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram409_left : Option (Grid 12) := box19941_30_gram409_leftRows.map Grid.ofRows
private theorem box19941_30_gram409_left_eq : splitChild? row19941Orientation.signs box19941_30_gram409_run0 0 0 4 11 (86013174373092) false = box19941_30_gram409_left := by decide +kernel

private def box19941_30_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram409_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram409_right : Option (Grid 12) := box19941_30_gram409_rightRows.map Grid.ofRows
private theorem box19941_30_gram409_right_eq : splitChild? row19941Orientation.signs box19941_30_gram409_run0 0 0 4 11 (86013174373092) true = box19941_30_gram409_right := by decide +kernel

private def box19941_30_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram409_left.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a786a761b460b4a674b671b7419041612074ba60b4917487b364b19781b671b74174bab6a791a4a674a8b381736152653264b1b741703171ba63b8a1b440b1b671))).map Grid.toRows)
private def box19941_30_gram410_run0 : Option (Grid 12) := box19941_30_gram410_run0Rows.map Grid.ofRows
private theorem box19941_30_gram410_run0_eq : (box19941_30_gram409_left.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a786a761b460b4a674b671b7419041612074ba60b4917487b364b19781b671b74174bab6a791a4a674a8b381736152653264b1b741703171ba63b8a1b440b1b671)) = box19941_30_gram410_run0 := by decide +kernel

private def box19941_30_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_run0.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a7))).map Grid.toRows)
private def box19941_30_gram410_run32 : Option (Grid 12) := box19941_30_gram410_run32Rows.map Grid.ofRows
private theorem box19941_30_gram410_run32_eq : (box19941_30_gram410_run0.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a7)) = box19941_30_gram410_run32 := by decide +kernel

private def box19941_30_gram410_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_run32.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081))).map Grid.toRows)
private def box19941_30_gram410_run64 : Option (Grid 12) := box19941_30_gram410_run64Rows.map Grid.ofRows
private theorem box19941_30_gram410_run64_eq : (box19941_30_gram410_run32.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081)) = box19941_30_gram410_run64 := by decide +kernel

private def box19941_30_gram410_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_run64.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094))).map Grid.toRows)
private def box19941_30_gram410_run96 : Option (Grid 12) := box19941_30_gram410_run96Rows.map Grid.ofRows
private theorem box19941_30_gram410_run96_eq : (box19941_30_gram410_run64.bind (run row19941Orientation.signs 32 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094)) = box19941_30_gram410_run96 := by decide +kernel

private def box19941_30_gram410_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_run96.bind (run row19941Orientation.signs 8 0x60949074906292b19761b9806180b265))).map Grid.toRows)
private def box19941_30_gram410_run128 : Option (Grid 12) := box19941_30_gram410_run128Rows.map Grid.ofRows
private theorem box19941_30_gram410_run128_eq : (box19941_30_gram410_run96.bind (run row19941Orientation.signs 8 0x60949074906292b19761b9806180b265)) = box19941_30_gram410_run128 := by decide +kernel

private theorem box19941_30_gram410_run : box19941_30_gram409_left.bind (run row19941Orientation.signs 136 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a786a761b460b4a674b671b7419041612074ba60b4917487b364b19781b671b74174bab6a791a4a674a8b381736152653264b1b741703171ba63b8a1b440b1b671) = box19941_30_gram410_run128 :=
  run_from_eq row19941Orientation.signs 32 104 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a786a761b460b4a674b671b7419041612074ba60b4917487b364b19781b671b74174bab6a791a4a674a8b381736152653264b1b741703171ba63b8a1b440b1b671 box19941_30_gram410_run0_eq (run_from_eq row19941Orientation.signs 32 72 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a7 box19941_30_gram410_run32_eq (run_from_eq row19941Orientation.signs 32 40 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081 box19941_30_gram410_run64_eq (run_from_eq row19941Orientation.signs 32 8 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094 box19941_30_gram410_run96_eq (box19941_30_gram410_run128_eq))))

private def box19941_30_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram410_run128 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram410_left : Option (Grid 12) := box19941_30_gram410_leftRows.map Grid.ofRows
private theorem box19941_30_gram410_left_eq : splitChild? row19941Orientation.signs box19941_30_gram410_run128 0 0 1 11 (91626854615041) false = box19941_30_gram410_left := by decide +kernel

private def box19941_30_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram410_run128 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram410_right : Option (Grid 12) := box19941_30_gram410_rightRows.map Grid.ofRows
private theorem box19941_30_gram410_right_eq : splitChild? row19941Orientation.signs box19941_30_gram410_run128 0 0 1 11 (91626854615041) true = box19941_30_gram410_right := by decide +kernel

private def box19941_30_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_left.bind (run row19941Orientation.signs 25 0xa910a096a694a09491749074a964a971a051749064909180974074ba71baa1b4917490749062605292b150b140b1b7419740))).map Grid.toRows)
private def box19941_30_gram411_run0 : Option (Grid 12) := box19941_30_gram411_run0Rows.map Grid.ofRows
private theorem box19941_30_gram411_run0_eq : (box19941_30_gram410_left.bind (run row19941Orientation.signs 25 0xa910a096a694a09491749074a964a971a051749064909180974074ba71baa1b4917490749062605292b150b140b1b7419740)) = box19941_30_gram411_run0 := by decide +kernel

private theorem box19941_30_gram411_run : box19941_30_gram410_left.bind (run row19941Orientation.signs 25 0xa910a096a694a09491749074a964a971a051749064909180974074ba71baa1b4917490749062605292b150b140b1b7419740) = box19941_30_gram411_run0 :=
  box19941_30_gram411_run0_eq

def box19941_30_gram411 : Tree 12 := .close 25 0xa910a096a694a09491749074a964a971a051749064909180974074ba71baa1b4917490749062605292b150b140b1b7419740
private theorem box19941_30_gram411_checked : box19941_30_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram410_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram411_run (by decide +kernel)

private def box19941_30_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram410_right.bind (run row19941Orientation.signs 15 0x9074906240317490974074ba60949062605243b192b150b140b1b731b031))).map Grid.toRows)
private def box19941_30_gram412_run0 : Option (Grid 12) := box19941_30_gram412_run0Rows.map Grid.ofRows
private theorem box19941_30_gram412_run0_eq : (box19941_30_gram410_right.bind (run row19941Orientation.signs 15 0x9074906240317490974074ba60949062605243b192b150b140b1b731b031)) = box19941_30_gram412_run0 := by decide +kernel

private theorem box19941_30_gram412_run : box19941_30_gram410_right.bind (run row19941Orientation.signs 15 0x9074906240317490974074ba60949062605243b192b150b140b1b731b031) = box19941_30_gram412_run0 :=
  box19941_30_gram412_run0_eq

def box19941_30_gram412 : Tree 12 := .close 15 0x9074906240317490974074ba60949062605243b192b150b140b1b731b031
private theorem box19941_30_gram412_checked : box19941_30_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram410_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram412_run (by decide +kernel)

def box19941_30_gram410 : Tree 12 := .split 136 0x60949074906292b19761b9806180b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b46094917490749062653264b192b18691b6719761b980618063b8b26561b460b491749062653264b192b18691b6719761618063b8b26561b460b4917464b186919081b67197616120b6a761b460b4b974a974a67491748073653264b19781b671612074ba63b8b6a761b460b4a674917487b364b1b7a19781b671b741612074bab6a786a761b460b4a674b671b7419041612074ba60b4917487b364b19781b671b74174bab6a791a4a674a8b381736152653264b1b741703171ba63b8a1b440b1b671 1 11 (91626854615041) box19941_30_gram411 box19941_30_gram412
private theorem box19941_30_gram410_checked : box19941_30_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram409_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram410_run box19941_30_gram410_left_eq box19941_30_gram410_right_eq box19941_30_gram411_checked box19941_30_gram412_checked

private def box19941_30_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram409_right.bind (run row19941Orientation.signs 32 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b190817541903140316370612074ba9375b26597b460b495a4b974917464b1b7a19781b6714371a051b741703174ba71bab6a7a9b4a5b4a1b461b4a67487b364b154b140b1b671b741))).map Grid.toRows)
private def box19941_30_gram413_run0 : Option (Grid 12) := box19941_30_gram413_run0Rows.map Grid.ofRows
private theorem box19941_30_gram413_run0_eq : (box19941_30_gram409_right.bind (run row19941Orientation.signs 32 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b190817541903140316370612074ba9375b26597b460b495a4b974917464b1b7a19781b6714371a051b741703174ba71bab6a7a9b4a5b4a1b461b4a67487b364b154b140b1b671b741)) = box19941_30_gram413_run0 := by decide +kernel

private def box19941_30_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram413_run0.bind (run row19941Orientation.signs 19 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b19081754190314031))).map Grid.toRows)
private def box19941_30_gram413_run32 : Option (Grid 12) := box19941_30_gram413_run32Rows.map Grid.ofRows
private theorem box19941_30_gram413_run32_eq : (box19941_30_gram413_run0.bind (run row19941Orientation.signs 19 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b19081754190314031)) = box19941_30_gram413_run32 := by decide +kernel

private theorem box19941_30_gram413_run : box19941_30_gram409_right.bind (run row19941Orientation.signs 51 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b190817541903140316370612074ba9375b26597b460b495a4b974917464b1b7a19781b6714371a051b741703174ba71bab6a7a9b4a5b4a1b461b4a67487b364b154b140b1b671b741) = box19941_30_gram413_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b190817541903140316370612074ba9375b26597b460b495a4b974917464b1b7a19781b6714371a051b741703174ba71bab6a7a9b4a5b4a1b461b4a67487b364b154b140b1b671b741 box19941_30_gram413_run0_eq (box19941_30_gram413_run32_eq)

def box19941_30_gram413 : Tree 12 := .close 51 0xa940a910a096a076a67575b46094a974a674917490749062653264b192b190817541903140316370612074ba9375b26597b460b495a4b974917464b1b7a19781b6714371a051b741703174ba71bab6a7a9b4a5b4a1b461b4a67487b364b154b140b1b671b741
private theorem box19941_30_gram413_checked : box19941_30_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram409_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram413_run (by decide +kernel)

def box19941_30_gram409 : Tree 12 := .split 18 0x6120b6a7617575b491a4a974a6536052653250b174ba63b887b381b3b073a3b1b671b731 4 11 (86013174373092) box19941_30_gram410 box19941_30_gram413
private theorem box19941_30_gram409_checked : box19941_30_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram408_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram409_run box19941_30_gram409_left_eq box19941_30_gram409_right_eq box19941_30_gram410_checked box19941_30_gram413_checked

private def box19941_30_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram408_right.bind (run row19941Orientation.signs 6 0x653263206120605250b1b073))).map Grid.toRows)
private def box19941_30_gram414_run0 : Option (Grid 12) := box19941_30_gram414_run0Rows.map Grid.ofRows
private theorem box19941_30_gram414_run0_eq : (box19941_30_gram408_right.bind (run row19941Orientation.signs 6 0x653263206120605250b1b073)) = box19941_30_gram414_run0 := by decide +kernel

private theorem box19941_30_gram414_run : box19941_30_gram408_right.bind (run row19941Orientation.signs 6 0x653263206120605250b1b073) = box19941_30_gram414_run0 :=
  box19941_30_gram414_run0_eq

private def box19941_30_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram414_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram414_left : Option (Grid 12) := box19941_30_gram414_leftRows.map Grid.ofRows
private theorem box19941_30_gram414_left_eq : splitChild? row19941Orientation.signs box19941_30_gram414_run0 0 0 4 11 (86013174373092) false = box19941_30_gram414_left := by decide +kernel

private def box19941_30_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram414_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram414_right : Option (Grid 12) := box19941_30_gram414_rightRows.map Grid.ofRows
private theorem box19941_30_gram414_right_eq : splitChild? row19941Orientation.signs box19941_30_gram414_run0 0 0 4 11 (86013174373092) true = box19941_30_gram414_right := by decide +kernel

private def box19941_30_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram414_left.bind (run row19941Orientation.signs 5 0x74bab754a25175b454b1))).map Grid.toRows)
private def box19941_30_gram415_run0 : Option (Grid 12) := box19941_30_gram415_run0Rows.map Grid.ofRows
private theorem box19941_30_gram415_run0_eq : (box19941_30_gram414_left.bind (run row19941Orientation.signs 5 0x74bab754a25175b454b1)) = box19941_30_gram415_run0 := by decide +kernel

private theorem box19941_30_gram415_run : box19941_30_gram414_left.bind (run row19941Orientation.signs 5 0x74bab754a25175b454b1) = box19941_30_gram415_run0 :=
  box19941_30_gram415_run0_eq

private def box19941_30_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram415_run0 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram415_left : Option (Grid 12) := box19941_30_gram415_leftRows.map Grid.ofRows
private theorem box19941_30_gram415_left_eq : splitChild? row19941Orientation.signs box19941_30_gram415_run0 0 0 1 11 (91626854615041) false = box19941_30_gram415_left := by decide +kernel

private def box19941_30_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram415_run0 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram415_right : Option (Grid 12) := box19941_30_gram415_rightRows.map Grid.ofRows
private theorem box19941_30_gram415_right_eq : splitChild? row19941Orientation.signs box19941_30_gram415_run0 0 0 1 11 (91626854615041) true = box19941_30_gram415_right := by decide +kernel

private def box19941_30_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram415_left.bind (run row19941Orientation.signs 32 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b671612074ba91a4a97487b3b7a1b74174bab6a7a6536532b74174ba6175b74174bab74174bab741a34174bab754632074ba71baa5b4a1b4b754605254b150b140b1b051))).map Grid.toRows)
private def box19941_30_gram416_run0 : Option (Grid 12) := box19941_30_gram416_run0Rows.map Grid.ofRows
private theorem box19941_30_gram416_run0_eq : (box19941_30_gram415_left.bind (run row19941Orientation.signs 32 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b671612074ba91a4a97487b3b7a1b74174bab6a7a6536532b74174ba6175b74174bab74174bab741a34174bab754632074ba71baa5b4a1b4b754605254b150b140b1b051)) = box19941_30_gram416_run0 := by decide +kernel

private def box19941_30_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram416_run0.bind (run row19941Orientation.signs 32 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b6716120))).map Grid.toRows)
private def box19941_30_gram416_run32 : Option (Grid 12) := box19941_30_gram416_run32Rows.map Grid.ofRows
private theorem box19941_30_gram416_run32_eq : (box19941_30_gram416_run0.bind (run row19941Orientation.signs 32 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b6716120)) = box19941_30_gram416_run32 := by decide +kernel

private def box19941_30_gram416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram416_run32.bind (run row19941Orientation.signs 5 0xa971a96191b0b9809740))).map Grid.toRows)
private def box19941_30_gram416_run64 : Option (Grid 12) := box19941_30_gram416_run64Rows.map Grid.ofRows
private theorem box19941_30_gram416_run64_eq : (box19941_30_gram416_run32.bind (run row19941Orientation.signs 5 0xa971a96191b0b9809740)) = box19941_30_gram416_run64 := by decide +kernel

private theorem box19941_30_gram416_run : box19941_30_gram415_left.bind (run row19941Orientation.signs 69 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b671612074ba91a4a97487b3b7a1b74174bab6a7a6536532b74174ba6175b74174bab74174bab741a34174bab754632074ba71baa5b4a1b4b754605254b150b140b1b051) = box19941_30_gram416_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b671612074ba91a4a97487b3b7a1b74174bab6a7a6536532b74174ba6175b74174bab74174bab741a34174bab754632074ba71baa5b4a1b4b754605254b150b140b1b051 box19941_30_gram416_run0_eq (run_from_eq row19941Orientation.signs 32 5 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b6716120 box19941_30_gram416_run32_eq (box19941_30_gram416_run64_eq))

def box19941_30_gram416 : Tree 12 := .close 69 0xa971a96191b0b980974061a7a67575b461b491749074b06390626152653264b192b197617541904163b061b0b63063b8b6a7b26561b460b4b974a974a6749174807364b19781b671612074ba91a4a97487b3b7a1b74174bab6a7a6536532b74174ba6175b74174bab74174bab741a34174bab754632074ba71baa5b4a1b4b754605254b150b140b1b051
private theorem box19941_30_gram416_checked : box19941_30_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram415_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram416_run (by decide +kernel)

private def box19941_30_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram415_right.bind (run row19941Orientation.signs 17 0xb6a784b08073a653a051a34171ba6175a5b4a1b487b3605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_30_gram417_run0 : Option (Grid 12) := box19941_30_gram417_run0Rows.map Grid.ofRows
private theorem box19941_30_gram417_run0_eq : (box19941_30_gram415_right.bind (run row19941Orientation.signs 17 0xb6a784b08073a653a051a34171ba6175a5b4a1b487b3605254b150b140b1b051b731)) = box19941_30_gram417_run0 := by decide +kernel

private theorem box19941_30_gram417_run : box19941_30_gram415_right.bind (run row19941Orientation.signs 17 0xb6a784b08073a653a051a34171ba6175a5b4a1b487b3605254b150b140b1b051b731) = box19941_30_gram417_run0 :=
  box19941_30_gram417_run0_eq

private def box19941_30_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram417_run0 0 0 3 11 (-102854215098940) false).map Grid.toRows)
private def box19941_30_gram417_left : Option (Grid 12) := box19941_30_gram417_leftRows.map Grid.ofRows
private theorem box19941_30_gram417_left_eq : splitChild? row19941Orientation.signs box19941_30_gram417_run0 0 0 3 11 (-102854215098940) false = box19941_30_gram417_left := by decide +kernel

private def box19941_30_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram417_run0 0 0 3 11 (-102854215098940) true).map Grid.toRows)
private def box19941_30_gram417_right : Option (Grid 12) := box19941_30_gram417_rightRows.map Grid.ofRows
private theorem box19941_30_gram417_right_eq : splitChild? row19941Orientation.signs box19941_30_gram417_run0 0 0 3 11 (-102854215098940) true = box19941_30_gram417_right := by decide +kernel

private def box19941_30_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram417_left.bind (run row19941Orientation.signs 32 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b192b19081976190416120b26561b460b4b974917481738073605264b150b140b19781b671b741612074bab6a760b4918487b381b3b07364b1b7a1b671b251b731))).map Grid.toRows)
private def box19941_30_gram418_run0 : Option (Grid 12) := box19941_30_gram418_run0Rows.map Grid.ofRows
private theorem box19941_30_gram418_run0_eq : (box19941_30_gram417_left.bind (run row19941Orientation.signs 32 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b192b19081976190416120b26561b460b4b974917481738073605264b150b140b19781b671b741612074bab6a760b4918487b381b3b07364b1b7a1b671b251b731)) = box19941_30_gram418_run0 := by decide +kernel

private def box19941_30_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram418_run0.bind (run row19941Orientation.signs 18 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b1))).map Grid.toRows)
private def box19941_30_gram418_run32 : Option (Grid 12) := box19941_30_gram418_run32Rows.map Grid.ofRows
private theorem box19941_30_gram418_run32_eq : (box19941_30_gram418_run0.bind (run row19941Orientation.signs 18 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b1)) = box19941_30_gram418_run32 := by decide +kernel

private theorem box19941_30_gram418_run : box19941_30_gram417_left.bind (run row19941Orientation.signs 50 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b192b19081976190416120b26561b460b4b974917481738073605264b150b140b19781b671b741612074bab6a760b4918487b381b3b07364b1b7a1b671b251b731) = box19941_30_gram418_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b192b19081976190416120b26561b460b4b974917481738073605264b150b140b19781b671b741612074bab6a760b4918487b381b3b07364b1b7a1b671b251b731 box19941_30_gram418_run0_eq (box19941_30_gram418_run32_eq)

def box19941_30_gram418 : Tree 12 := .close 50 0xa910a096a9b46094a9749174907490627490b9809180b94097406094a6749074906264b192b19081976190416120b26561b460b4b974917481738073605264b150b140b19781b671b741612074bab6a760b4918487b381b3b07364b1b7a1b671b251b731
private theorem box19941_30_gram418_checked : box19941_30_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram417_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram418_run (by decide +kernel)

private def box19941_30_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram417_right.bind (run row19941Orientation.signs 21 0xa362a63263b063203210b6a7a3b521b5a2b3a653b253a2535362b63221306320321021b5b253b671b251))).map Grid.toRows)
private def box19941_30_gram419_run0 : Option (Grid 12) := box19941_30_gram419_run0Rows.map Grid.ofRows
private theorem box19941_30_gram419_run0_eq : (box19941_30_gram417_right.bind (run row19941Orientation.signs 21 0xa362a63263b063203210b6a7a3b521b5a2b3a653b253a2535362b63221306320321021b5b253b671b251)) = box19941_30_gram419_run0 := by decide +kernel

private theorem box19941_30_gram419_run : box19941_30_gram417_right.bind (run row19941Orientation.signs 21 0xa362a63263b063203210b6a7a3b521b5a2b3a653b253a2535362b63221306320321021b5b253b671b251) = box19941_30_gram419_run0 :=
  box19941_30_gram419_run0_eq

def box19941_30_gram419 : Tree 12 := .close 21 0xa362a63263b063203210b6a7a3b521b5a2b3a653b253a2535362b63221306320321021b5b253b671b251
private theorem box19941_30_gram419_checked : box19941_30_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram417_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram419_run (by decide +kernel)

def box19941_30_gram417 : Tree 12 := .split 17 0xb6a784b08073a653a051a34171ba6175a5b4a1b487b3605254b150b140b1b051b731 3 11 (-102854215098940) box19941_30_gram418 box19941_30_gram419
private theorem box19941_30_gram417_checked : box19941_30_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram415_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram417_run box19941_30_gram417_left_eq box19941_30_gram417_right_eq box19941_30_gram418_checked box19941_30_gram419_checked

def box19941_30_gram415 : Tree 12 := .split 5 0x74bab754a25175b454b1 1 11 (91626854615041) box19941_30_gram416 box19941_30_gram417
private theorem box19941_30_gram415_checked : box19941_30_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram414_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram415_run box19941_30_gram415_left_eq box19941_30_gram415_right_eq box19941_30_gram416_checked box19941_30_gram417_checked

private def box19941_30_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram414_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b063b6535362506260526532403164b063b06370b6a765a764a775b460b4a6b164b1b6714371b741754174bab6a76175a65375b1b7a1b741a341703175ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_30_gram420_run0 : Option (Grid 12) := box19941_30_gram420_run0Rows.map Grid.ofRows
private theorem box19941_30_gram420_run0_eq : (box19941_30_gram414_right.bind (run row19941Orientation.signs 32 0x10b550b4b064b063b6535362506260526532403164b063b06370b6a765a764a775b460b4a6b164b1b6714371b741754174bab6a76175a65375b1b7a1b741a341703175ba74ba71baa5b4a1b454b140b1)) = box19941_30_gram420_run0 := by decide +kernel

private def box19941_30_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram420_run0.bind (run row19941Orientation.signs 8 0x10b550b4b064b063b653536250626052))).map Grid.toRows)
private def box19941_30_gram420_run32 : Option (Grid 12) := box19941_30_gram420_run32Rows.map Grid.ofRows
private theorem box19941_30_gram420_run32_eq : (box19941_30_gram420_run0.bind (run row19941Orientation.signs 8 0x10b550b4b064b063b653536250626052)) = box19941_30_gram420_run32 := by decide +kernel

private theorem box19941_30_gram420_run : box19941_30_gram414_right.bind (run row19941Orientation.signs 40 0x10b550b4b064b063b6535362506260526532403164b063b06370b6a765a764a775b460b4a6b164b1b6714371b741754174bab6a76175a65375b1b7a1b741a341703175ba74ba71baa5b4a1b454b140b1) = box19941_30_gram420_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x10b550b4b064b063b6535362506260526532403164b063b06370b6a765a764a775b460b4a6b164b1b6714371b741754174bab6a76175a65375b1b7a1b741a341703175ba74ba71baa5b4a1b454b140b1 box19941_30_gram420_run0_eq (box19941_30_gram420_run32_eq)

def box19941_30_gram420 : Tree 12 := .close 40 0x10b550b4b064b063b6535362506260526532403164b063b06370b6a765a764a775b460b4a6b164b1b6714371b741754174bab6a76175a65375b1b7a1b741a341703175ba74ba71baa5b4a1b454b140b1
private theorem box19941_30_gram420_checked : box19941_30_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram414_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram420_run (by decide +kernel)

def box19941_30_gram414 : Tree 12 := .split 6 0x653263206120605250b1b073 4 11 (86013174373092) box19941_30_gram415 box19941_30_gram420
private theorem box19941_30_gram414_checked : box19941_30_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram408_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram414_run box19941_30_gram414_left_eq box19941_30_gram414_right_eq box19941_30_gram415_checked box19941_30_gram420_checked

def box19941_30_gram408 : Tree 12 := .split 23 0x6532657163206120605250b16571b073703170b4b0737081435175ba74ba71baa5b4a1b481b354b1b251b051b731 3 11 (-108467895340889) box19941_30_gram409 box19941_30_gram414
private theorem box19941_30_gram408_checked : box19941_30_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram400_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram408_run box19941_30_gram408_left_eq box19941_30_gram408_right_eq box19941_30_gram409_checked box19941_30_gram414_checked

def box19941_30_gram400 : Tree 12 := .split 0 0x0 1 11 (86013174373092) box19941_30_gram401 box19941_30_gram408
private theorem box19941_30_gram400_checked : box19941_30_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram399_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram400_run box19941_30_gram400_left_eq box19941_30_gram400_right_eq box19941_30_gram401_checked box19941_30_gram408_checked

private def box19941_30_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram399_right.bind (run row19941Orientation.signs 2 0x43bab083))).map Grid.toRows)
private def box19941_30_gram421_run0 : Option (Grid 12) := box19941_30_gram421_run0Rows.map Grid.ofRows
private theorem box19941_30_gram421_run0_eq : (box19941_30_gram399_right.bind (run row19941Orientation.signs 2 0x43bab083)) = box19941_30_gram421_run0 := by decide +kernel

private theorem box19941_30_gram421_run : box19941_30_gram399_right.bind (run row19941Orientation.signs 2 0x43bab083) = box19941_30_gram421_run0 :=
  box19941_30_gram421_run0_eq

private def box19941_30_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram421_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram421_left : Option (Grid 12) := box19941_30_gram421_leftRows.map Grid.ofRows
private theorem box19941_30_gram421_left_eq : splitChild? row19941Orientation.signs box19941_30_gram421_run0 0 0 1 11 (86013174373092) false = box19941_30_gram421_left := by decide +kernel

private def box19941_30_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram421_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram421_right : Option (Grid 12) := box19941_30_gram421_rightRows.map Grid.ofRows
private theorem box19941_30_gram421_right_eq : splitChild? row19941Orientation.signs box19941_30_gram421_run0 0 0 1 11 (86013174373092) true = box19941_30_gram421_right := by decide +kernel

private def box19941_30_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram421_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram422_run0 : Option (Grid 12) := box19941_30_gram422_run0Rows.map Grid.ofRows
private theorem box19941_30_gram422_run0_eq : (box19941_30_gram421_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram422_run0 := by decide +kernel

private theorem box19941_30_gram422_run : box19941_30_gram421_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram422_run0 :=
  box19941_30_gram422_run0_eq

def box19941_30_gram422 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram422_checked : box19941_30_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram421_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram422_run (by decide +kernel)

private def box19941_30_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram421_right.bind (run row19941Orientation.signs 32 0xb07370b4b754b07374ba70b4b75475ba74bab75474bab75475ba74bab75475ba74bab75475ba74bab75475bab754a5b3743075baa3544031a5b170814351a1b481b354b1b051b731))).map Grid.toRows)
private def box19941_30_gram423_run0 : Option (Grid 12) := box19941_30_gram423_run0Rows.map Grid.ofRows
private theorem box19941_30_gram423_run0_eq : (box19941_30_gram421_right.bind (run row19941Orientation.signs 32 0xb07370b4b754b07374ba70b4b75475ba74bab75474bab75475ba74bab75475ba74bab75475ba74bab75475bab754a5b3743075baa3544031a5b170814351a1b481b354b1b051b731)) = box19941_30_gram423_run0 := by decide +kernel

private def box19941_30_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram423_run0.bind (run row19941Orientation.signs 4 0xb07370b4b754b073))).map Grid.toRows)
private def box19941_30_gram423_run32 : Option (Grid 12) := box19941_30_gram423_run32Rows.map Grid.ofRows
private theorem box19941_30_gram423_run32_eq : (box19941_30_gram423_run0.bind (run row19941Orientation.signs 4 0xb07370b4b754b073)) = box19941_30_gram423_run32 := by decide +kernel

private theorem box19941_30_gram423_run : box19941_30_gram421_right.bind (run row19941Orientation.signs 36 0xb07370b4b754b07374ba70b4b75475ba74bab75474bab75475ba74bab75475ba74bab75475ba74bab75475bab754a5b3743075baa3544031a5b170814351a1b481b354b1b051b731) = box19941_30_gram423_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb07370b4b754b07374ba70b4b75475ba74bab75474bab75475ba74bab75475ba74bab75475ba74bab75475bab754a5b3743075baa3544031a5b170814351a1b481b354b1b051b731 box19941_30_gram423_run0_eq (box19941_30_gram423_run32_eq)

private def box19941_30_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram423_run32 0 0 3 11 (-86013174373093) false).map Grid.toRows)
private def box19941_30_gram423_left : Option (Grid 12) := box19941_30_gram423_leftRows.map Grid.ofRows
private theorem box19941_30_gram423_left_eq : splitChild? row19941Orientation.signs box19941_30_gram423_run32 0 0 3 11 (-86013174373093) false = box19941_30_gram423_left := by decide +kernel

private def box19941_30_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram423_run32 0 0 3 11 (-86013174373093) true).map Grid.toRows)
private def box19941_30_gram423_right : Option (Grid 12) := box19941_30_gram423_rightRows.map Grid.ofRows
private theorem box19941_30_gram423_right_eq : splitChild? row19941Orientation.signs box19941_30_gram423_run32 0 0 3 11 (-86013174373093) true = box19941_30_gram423_right := by decide +kernel

private def box19941_30_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram423_left.bind (run row19941Orientation.signs 4 0xb73070b4b07374ba))).map Grid.toRows)
private def box19941_30_gram424_run0 : Option (Grid 12) := box19941_30_gram424_run0Rows.map Grid.ofRows
private theorem box19941_30_gram424_run0_eq : (box19941_30_gram423_left.bind (run row19941Orientation.signs 4 0xb73070b4b07374ba)) = box19941_30_gram424_run0 := by decide +kernel

private theorem box19941_30_gram424_run : box19941_30_gram423_left.bind (run row19941Orientation.signs 4 0xb73070b4b07374ba) = box19941_30_gram424_run0 :=
  box19941_30_gram424_run0_eq

private def box19941_30_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram424_run0 0 0 4 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram424_left : Option (Grid 12) := box19941_30_gram424_leftRows.map Grid.ofRows
private theorem box19941_30_gram424_left_eq : splitChild? row19941Orientation.signs box19941_30_gram424_run0 0 0 4 11 (86013174373092) false = box19941_30_gram424_left := by decide +kernel

private def box19941_30_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram424_run0 0 0 4 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram424_right : Option (Grid 12) := box19941_30_gram424_rightRows.map Grid.ofRows
private theorem box19941_30_gram424_right_eq : splitChild? row19941Orientation.signs box19941_30_gram424_run0 0 0 4 11 (86013174373092) true = box19941_30_gram424_right := by decide +kernel

private def box19941_30_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram424_left.bind (run row19941Orientation.signs 12 0x10b3b031b0a3a073a3b1a051703171baa3b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram425_run0 : Option (Grid 12) := box19941_30_gram425_run0Rows.map Grid.ofRows
private theorem box19941_30_gram425_run0_eq : (box19941_30_gram424_left.bind (run row19941Orientation.signs 12 0x10b3b031b0a3a073a3b1a051703171baa3b5a5b4a1b454b1)) = box19941_30_gram425_run0 := by decide +kernel

private theorem box19941_30_gram425_run : box19941_30_gram424_left.bind (run row19941Orientation.signs 12 0x10b3b031b0a3a073a3b1a051703171baa3b5a5b4a1b454b1) = box19941_30_gram425_run0 :=
  box19941_30_gram425_run0_eq

def box19941_30_gram425 : Tree 12 := .close 12 0x10b3b031b0a3a073a3b1a051703171baa3b5a5b4a1b454b1
private theorem box19941_30_gram425_checked : box19941_30_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram424_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram425_run (by decide +kernel)

private def box19941_30_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram424_right.bind (run row19941Orientation.signs 9 0x704343b1437174bab7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_30_gram426_run0 : Option (Grid 12) := box19941_30_gram426_run0Rows.map Grid.ofRows
private theorem box19941_30_gram426_run0_eq : (box19941_30_gram424_right.bind (run row19941Orientation.signs 9 0x704343b1437174bab7a1b74174ba71baa1b4)) = box19941_30_gram426_run0 := by decide +kernel

private theorem box19941_30_gram426_run : box19941_30_gram424_right.bind (run row19941Orientation.signs 9 0x704343b1437174bab7a1b74174ba71baa1b4) = box19941_30_gram426_run0 :=
  box19941_30_gram426_run0_eq

def box19941_30_gram426 : Tree 12 := .close 9 0x704343b1437174bab7a1b74174ba71baa1b4
private theorem box19941_30_gram426_checked : box19941_30_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram424_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram426_run (by decide +kernel)

def box19941_30_gram424 : Tree 12 := .split 4 0xb73070b4b07374ba 4 11 (86013174373092) box19941_30_gram425 box19941_30_gram426
private theorem box19941_30_gram424_checked : box19941_30_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram423_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram424_run box19941_30_gram424_left_eq box19941_30_gram424_right_eq box19941_30_gram425_checked box19941_30_gram426_checked

private def box19941_30_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram423_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram427_run0 : Option (Grid 12) := box19941_30_gram427_run0Rows.map Grid.ofRows
private theorem box19941_30_gram427_run0_eq : (box19941_30_gram423_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram427_run0 := by decide +kernel

private theorem box19941_30_gram427_run : box19941_30_gram423_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram427_run0 :=
  box19941_30_gram427_run0_eq

def box19941_30_gram427 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram427_checked : box19941_30_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram423_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram427_run (by decide +kernel)

def box19941_30_gram423 : Tree 12 := .split 36 0xb07370b4b754b07374ba70b4b75475ba74bab75474bab75475ba74bab75475ba74bab75475ba74bab75475bab754a5b3743075baa3544031a5b170814351a1b481b354b1b051b731 3 11 (-86013174373093) box19941_30_gram424 box19941_30_gram427
private theorem box19941_30_gram423_checked : box19941_30_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram421_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram423_run box19941_30_gram423_left_eq box19941_30_gram423_right_eq box19941_30_gram424_checked box19941_30_gram427_checked

def box19941_30_gram421 : Tree 12 := .split 2 0x43bab083 1 11 (86013174373092) box19941_30_gram422 box19941_30_gram423
private theorem box19941_30_gram421_checked : box19941_30_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram399_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram421_run box19941_30_gram421_left_eq box19941_30_gram421_right_eq box19941_30_gram422_checked box19941_30_gram423_checked

def box19941_30_gram399 : Tree 12 := .split 0 0x0 3 11 (-97240534856991) box19941_30_gram400 box19941_30_gram421
theorem box19941_30_gram399_checked : box19941_30_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram398_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram399_run box19941_30_gram399_left_eq box19941_30_gram399_right_eq box19941_30_gram400_checked box19941_30_gram421_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
