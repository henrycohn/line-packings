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
private theorem box19941_27_gram167_run : box19941_27_gram141_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram141_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram141_right

private def box19941_27_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram141_right 0 0 3 11 (-147352259766689) false).map Grid.toRows)
private def box19941_27_gram167_left : Option (Grid 12) := box19941_27_gram167_leftRows.map Grid.ofRows
private theorem box19941_27_gram167_left_eq : splitChild? row19941Orientation.signs box19941_27_gram141_right 0 0 3 11 (-147352259766689) false = box19941_27_gram167_left := by decide +kernel

private def box19941_27_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram141_right 0 0 3 11 (-147352259766689) true).map Grid.toRows)
private def box19941_27_gram167_right : Option (Grid 12) := box19941_27_gram167_rightRows.map Grid.ofRows
private theorem box19941_27_gram167_right_eq : splitChild? row19941Orientation.signs box19941_27_gram141_right 0 0 3 11 (-147352259766689) true = box19941_27_gram167_right := by decide +kernel

private def box19941_27_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram167_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram168_run0 : Option (Grid 12) := box19941_27_gram168_run0Rows.map Grid.ofRows
private theorem box19941_27_gram168_run0_eq : (box19941_27_gram167_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram168_run0 := by decide +kernel

private theorem box19941_27_gram168_run : box19941_27_gram167_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram168_run0 :=
  box19941_27_gram168_run0_eq

def box19941_27_gram168 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram168_checked : box19941_27_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram168_run (by decide +kernel)

private theorem box19941_27_gram169_run : box19941_27_gram167_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram167_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram167_right

private def box19941_27_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram167_right 0 0 1 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram169_left : Option (Grid 12) := box19941_27_gram169_leftRows.map Grid.ofRows
private theorem box19941_27_gram169_left_eq : splitChild? row19941Orientation.signs box19941_27_gram167_right 0 0 1 11 (96003797649717) false = box19941_27_gram169_left := by decide +kernel

private def box19941_27_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram167_right 0 0 1 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram169_right : Option (Grid 12) := box19941_27_gram169_rightRows.map Grid.ofRows
private theorem box19941_27_gram169_right_eq : splitChild? row19941Orientation.signs box19941_27_gram167_right 0 0 1 11 (96003797649717) true = box19941_27_gram169_right := by decide +kernel

private def box19941_27_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram169_left.bind (run row19941Orientation.signs 3 0x74bab731b031))).map Grid.toRows)
private def box19941_27_gram170_run0 : Option (Grid 12) := box19941_27_gram170_run0Rows.map Grid.ofRows
private theorem box19941_27_gram170_run0_eq : (box19941_27_gram169_left.bind (run row19941Orientation.signs 3 0x74bab731b031)) = box19941_27_gram170_run0 := by decide +kernel

private theorem box19941_27_gram170_run : box19941_27_gram169_left.bind (run row19941Orientation.signs 3 0x74bab731b031) = box19941_27_gram170_run0 :=
  box19941_27_gram170_run0_eq

private def box19941_27_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram170_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram170_left : Option (Grid 12) := box19941_27_gram170_leftRows.map Grid.ofRows
private theorem box19941_27_gram170_left_eq : splitChild? row19941Orientation.signs box19941_27_gram170_run0 0 0 4 11 (96003797649717) false = box19941_27_gram170_left := by decide +kernel

private def box19941_27_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram170_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram170_right : Option (Grid 12) := box19941_27_gram170_rightRows.map Grid.ofRows
private theorem box19941_27_gram170_right_eq : splitChild? row19941Orientation.signs box19941_27_gram170_run0 0 0 4 11 (96003797649717) true = box19941_27_gram170_right := by decide +kernel

private def box19941_27_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram170_left.bind (run row19941Orientation.signs 22 0x90b19041917497b491a4b974a97474bab74174bab74174bab073b74174bab741703174ba71baa1b470b4b741))).map Grid.toRows)
private def box19941_27_gram171_run0 : Option (Grid 12) := box19941_27_gram171_run0Rows.map Grid.ofRows
private theorem box19941_27_gram171_run0_eq : (box19941_27_gram170_left.bind (run row19941Orientation.signs 22 0x90b19041917497b491a4b974a97474bab74174bab74174bab073b74174bab741703174ba71baa1b470b4b741)) = box19941_27_gram171_run0 := by decide +kernel

private theorem box19941_27_gram171_run : box19941_27_gram170_left.bind (run row19941Orientation.signs 22 0x90b19041917497b491a4b974a97474bab74174bab74174bab073b74174bab741703174ba71baa1b470b4b741) = box19941_27_gram171_run0 :=
  box19941_27_gram171_run0_eq

private def box19941_27_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram171_run0 0 0 3 11 (-132973647526789) false).map Grid.toRows)
private def box19941_27_gram171_left : Option (Grid 12) := box19941_27_gram171_leftRows.map Grid.ofRows
private theorem box19941_27_gram171_left_eq : splitChild? row19941Orientation.signs box19941_27_gram171_run0 0 0 3 11 (-132973647526789) false = box19941_27_gram171_left := by decide +kernel

private def box19941_27_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram171_run0 0 0 3 11 (-132973647526789) true).map Grid.toRows)
private def box19941_27_gram171_right : Option (Grid 12) := box19941_27_gram171_rightRows.map Grid.ofRows
private theorem box19941_27_gram171_right_eq : splitChild? row19941Orientation.signs box19941_27_gram171_run0 0 0 3 11 (-132973647526789) true = box19941_27_gram171_right := by decide +kernel

private def box19941_27_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram171_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram172_run0 : Option (Grid 12) := box19941_27_gram172_run0Rows.map Grid.ofRows
private theorem box19941_27_gram172_run0_eq : (box19941_27_gram171_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram172_run0 := by decide +kernel

private theorem box19941_27_gram172_run : box19941_27_gram171_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram172_run0 :=
  box19941_27_gram172_run0_eq

def box19941_27_gram172 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram172_checked : box19941_27_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram172_run (by decide +kernel)

private def box19941_27_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram171_right.bind (run row19941Orientation.signs 32 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b74174ba63b8b6a7b671b74174ba61b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7b671b74174baa67481b3b073b741))).map Grid.toRows)
private def box19941_27_gram173_run0 : Option (Grid 12) := box19941_27_gram173_run0Rows.map Grid.ofRows
private theorem box19941_27_gram173_run0_eq : (box19941_27_gram171_right.bind (run row19941Orientation.signs 32 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b74174ba63b8b6a7b671b74174ba61b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7b671b74174baa67481b3b073b741)) = box19941_27_gram173_run0 := by decide +kernel

private def box19941_27_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram173_run0.bind (run row19941Orientation.signs 25 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b741))).map Grid.toRows)
private def box19941_27_gram173_run32 : Option (Grid 12) := box19941_27_gram173_run32Rows.map Grid.ofRows
private theorem box19941_27_gram173_run32_eq : (box19941_27_gram173_run0.bind (run row19941Orientation.signs 25 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b741)) = box19941_27_gram173_run32 := by decide +kernel

private theorem box19941_27_gram173_run : box19941_27_gram171_right.bind (run row19941Orientation.signs 57 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b74174ba63b8b6a7b671b74174ba61b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7b671b74174baa67481b3b073b741) = box19941_27_gram173_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b74174ba63b8b6a7b671b74174ba61b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7b671b74174baa67481b3b073b741 box19941_27_gram173_run0_eq (box19941_27_gram173_run32_eq)

private def box19941_27_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram173_run32 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram173_left : Option (Grid 12) := box19941_27_gram173_leftRows.map Grid.ofRows
private theorem box19941_27_gram173_left_eq : splitChild? row19941Orientation.signs box19941_27_gram173_run32 0 0 1 11 (84708178831131) false = box19941_27_gram173_left := by decide +kernel

private def box19941_27_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram173_run32 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram173_right : Option (Grid 12) := box19941_27_gram173_rightRows.map Grid.ofRows
private theorem box19941_27_gram173_right_eq : splitChild? row19941Orientation.signs box19941_27_gram173_run32 0 0 1 11 (84708178831131) true = box19941_27_gram173_right := by decide +kernel

private def box19941_27_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram173_left.bind (run row19941Orientation.signs 32 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b160b19081b67197617251b7417541703161b074ba71ba63b8b6a74296b265a1b461b4b974a674917487b3605274b164b154b192b150b140b1b671b251b741b031))).map Grid.toRows)
private def box19941_27_gram174_run0 : Option (Grid 12) := box19941_27_gram174_run0Rows.map Grid.ofRows
private theorem box19941_27_gram174_run0_eq : (box19941_27_gram173_left.bind (run row19941Orientation.signs 32 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b160b19081b67197617251b7417541703161b074ba71ba63b8b6a74296b265a1b461b4b974a674917487b3605274b164b154b192b150b140b1b671b251b741b031)) = box19941_27_gram174_run0 := by decide +kernel

private def box19941_27_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram174_run0.bind (run row19941Orientation.signs 32 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b1))).map Grid.toRows)
private def box19941_27_gram174_run32 : Option (Grid 12) := box19941_27_gram174_run32Rows.map Grid.ofRows
private theorem box19941_27_gram174_run32_eq : (box19941_27_gram174_run0.bind (run row19941Orientation.signs 32 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b1)) = box19941_27_gram174_run32 := by decide +kernel

private def box19941_27_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram174_run32.bind (run row19941Orientation.signs 14 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152))).map Grid.toRows)
private def box19941_27_gram174_run64 : Option (Grid 12) := box19941_27_gram174_run64Rows.map Grid.ofRows
private theorem box19941_27_gram174_run64_eq : (box19941_27_gram174_run32.bind (run row19941Orientation.signs 14 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152)) = box19941_27_gram174_run64 := by decide +kernel

private theorem box19941_27_gram174_run : box19941_27_gram173_left.bind (run row19941Orientation.signs 78 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b160b19081b67197617251b7417541703161b074ba71ba63b8b6a74296b265a1b461b4b974a674917487b3605274b164b154b192b150b140b1b671b251b741b031) = box19941_27_gram174_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b160b19081b67197617251b7417541703161b074ba71ba63b8b6a74296b265a1b461b4b974a674917487b3605274b164b154b192b150b140b1b671b251b741b031 box19941_27_gram174_run0_eq (run_from_eq row19941Orientation.signs 32 14 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b1 box19941_27_gram174_run32_eq (box19941_27_gram174_run64_eq))

def box19941_27_gram174 : Tree 12 := .close 78 0xa41040bab0a7a196a096a076a694a0947094a9749174907490626152653274b140b1b091a9719271b7416490b980918063709740724072302130321074ba4296a07621b5b265609491749074817380739062653274b164b192b142b160b19081b67197617251b7417541703161b074ba71ba63b8b6a74296b265a1b461b4b974a674917487b3605274b164b154b192b150b140b1b671b251b741b031
private theorem box19941_27_gram174_checked : box19941_27_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram174_run (by decide +kernel)

private def box19941_27_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram173_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram175_run0 : Option (Grid 12) := box19941_27_gram175_run0Rows.map Grid.ofRows
private theorem box19941_27_gram175_run0_eq : (box19941_27_gram173_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram175_run0 := by decide +kernel

private theorem box19941_27_gram175_run : box19941_27_gram173_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram175_run0 :=
  box19941_27_gram175_run0_eq

def box19941_27_gram175 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram175_checked : box19941_27_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram175_run (by decide +kernel)

def box19941_27_gram173 : Tree 12 := .split 57 0x74bab6a797b461b4a6746152653264b1b74174ba63b8b6a761b4a67464b1b671b74174bab6a761b4a6746152653264b1b74174ba63b8b6a7b671b74174ba61b4a6746152653264b1b671b74174ba63b8b6a7a6746152653264b1b671b74174ba63b8b6a7b671b74174baa67481b3b073b741 1 11 (84708178831131) box19941_27_gram174 box19941_27_gram175
private theorem box19941_27_gram173_checked : box19941_27_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram173_run box19941_27_gram173_left_eq box19941_27_gram173_right_eq box19941_27_gram174_checked box19941_27_gram175_checked

def box19941_27_gram171 : Tree 12 := .split 22 0x90b19041917497b491a4b974a97474bab74174bab74174bab073b74174bab741703174ba71baa1b470b4b741 3 11 (-132973647526789) box19941_27_gram172 box19941_27_gram173
private theorem box19941_27_gram171_checked : box19941_27_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram171_run box19941_27_gram171_left_eq box19941_27_gram171_right_eq box19941_27_gram172_checked box19941_27_gram173_checked

private def box19941_27_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram170_right.bind (run row19941Orientation.signs 8 0xba71b74174bab74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_27_gram176_run0 : Option (Grid 12) := box19941_27_gram176_run0Rows.map Grid.ofRows
private theorem box19941_27_gram176_run0_eq : (box19941_27_gram170_right.bind (run row19941Orientation.signs 8 0xba71b74174bab74174ba71baa1b4b741)) = box19941_27_gram176_run0 := by decide +kernel

private theorem box19941_27_gram176_run : box19941_27_gram170_right.bind (run row19941Orientation.signs 8 0xba71b74174bab74174ba71baa1b4b741) = box19941_27_gram176_run0 :=
  box19941_27_gram176_run0_eq

def box19941_27_gram176 : Tree 12 := .close 8 0xba71b74174bab74174ba71baa1b4b741
private theorem box19941_27_gram176_checked : box19941_27_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram176_run (by decide +kernel)

def box19941_27_gram170 : Tree 12 := .split 3 0x74bab731b031 4 11 (96003797649717) box19941_27_gram171 box19941_27_gram176
private theorem box19941_27_gram170_checked : box19941_27_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram170_run box19941_27_gram170_left_eq box19941_27_gram170_right_eq box19941_27_gram171_checked box19941_27_gram176_checked

private def box19941_27_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram169_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram177_run0 : Option (Grid 12) := box19941_27_gram177_run0Rows.map Grid.ofRows
private theorem box19941_27_gram177_run0_eq : (box19941_27_gram169_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram177_run0 := by decide +kernel

private theorem box19941_27_gram177_run : box19941_27_gram169_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram177_run0 :=
  box19941_27_gram177_run0_eq

def box19941_27_gram177 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram177_checked : box19941_27_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram177_run (by decide +kernel)

def box19941_27_gram169 : Tree 12 := .split 0 0x0 1 11 (96003797649717) box19941_27_gram170 box19941_27_gram177
private theorem box19941_27_gram169_checked : box19941_27_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram169_run box19941_27_gram169_left_eq box19941_27_gram169_right_eq box19941_27_gram170_checked box19941_27_gram177_checked

def box19941_27_gram167 : Tree 12 := .split 0 0x0 3 11 (-147352259766689) box19941_27_gram168 box19941_27_gram169
theorem box19941_27_gram167_checked : box19941_27_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram167_run box19941_27_gram167_left_eq box19941_27_gram167_right_eq box19941_27_gram168_checked box19941_27_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
