module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram347_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram348_run0 : Option (Grid 12) := box19941_28_gram348_run0Rows.map Grid.ofRows
private theorem box19941_28_gram348_run0_eq : (box19941_28_gram347_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram348_run0 := by decide +kernel

private theorem box19941_28_gram348_run : box19941_28_gram347_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram348_run0 :=
  box19941_28_gram348_run0_eq

private def box19941_28_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram348_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram348_left : Option (Grid 12) := box19941_28_gram348_leftRows.map Grid.ofRows
private theorem box19941_28_gram348_left_eq : splitChild? row19941Orientation.signs box19941_28_gram348_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram348_left := by decide +kernel

private def box19941_28_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram348_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram348_right : Option (Grid 12) := box19941_28_gram348_rightRows.map Grid.ofRows
private theorem box19941_28_gram348_right_eq : splitChild? row19941Orientation.signs box19941_28_gram348_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram348_right := by decide +kernel

private def box19941_28_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram348_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_28_gram349_run0 : Option (Grid 12) := box19941_28_gram349_run0Rows.map Grid.ofRows
private theorem box19941_28_gram349_run0_eq : (box19941_28_gram348_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_28_gram349_run0 := by decide +kernel

private theorem box19941_28_gram349_run : box19941_28_gram348_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_28_gram349_run0 :=
  box19941_28_gram349_run0_eq

private def box19941_28_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram349_run0 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram349_left : Option (Grid 12) := box19941_28_gram349_leftRows.map Grid.ofRows
private theorem box19941_28_gram349_left_eq : splitChild? row19941Orientation.signs box19941_28_gram349_run0 0 0 4 11 (96415740332583) false = box19941_28_gram349_left := by decide +kernel

private def box19941_28_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram349_run0 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram349_right : Option (Grid 12) := box19941_28_gram349_rightRows.map Grid.ofRows
private theorem box19941_28_gram349_right_eq : splitChild? row19941Orientation.signs box19941_28_gram349_run0 0 0 4 11 (96415740332583) true = box19941_28_gram349_right := by decide +kernel

private def box19941_28_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram349_left.bind (run row19941Orientation.signs 1 0xa9b4))).map Grid.toRows)
private def box19941_28_gram350_run0 : Option (Grid 12) := box19941_28_gram350_run0Rows.map Grid.ofRows
private theorem box19941_28_gram350_run0_eq : (box19941_28_gram349_left.bind (run row19941Orientation.signs 1 0xa9b4)) = box19941_28_gram350_run0 := by decide +kernel

private theorem box19941_28_gram350_run : box19941_28_gram349_left.bind (run row19941Orientation.signs 1 0xa9b4) = box19941_28_gram350_run0 :=
  box19941_28_gram350_run0_eq

private def box19941_28_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram350_run0 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram350_left : Option (Grid 12) := box19941_28_gram350_leftRows.map Grid.ofRows
private theorem box19941_28_gram350_left_eq : splitChild? row19941Orientation.signs box19941_28_gram350_run0 0 0 1 11 (85142843986937) false = box19941_28_gram350_left := by decide +kernel

private def box19941_28_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram350_run0 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram350_right : Option (Grid 12) := box19941_28_gram350_rightRows.map Grid.ofRows
private theorem box19941_28_gram350_right_eq : splitChild? row19941Orientation.signs box19941_28_gram350_run0 0 0 1 11 (85142843986937) true = box19941_28_gram350_right := by decide +kernel

private def box19941_28_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram350_left.bind (run row19941Orientation.signs 6 0xa5b174ba71baa1b4b051b731))).map Grid.toRows)
private def box19941_28_gram351_run0 : Option (Grid 12) := box19941_28_gram351_run0Rows.map Grid.ofRows
private theorem box19941_28_gram351_run0_eq : (box19941_28_gram350_left.bind (run row19941Orientation.signs 6 0xa5b174ba71baa1b4b051b731)) = box19941_28_gram351_run0 := by decide +kernel

private theorem box19941_28_gram351_run : box19941_28_gram350_left.bind (run row19941Orientation.signs 6 0xa5b174ba71baa1b4b051b731) = box19941_28_gram351_run0 :=
  box19941_28_gram351_run0_eq

private def box19941_28_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram351_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram351_left : Option (Grid 12) := box19941_28_gram351_leftRows.map Grid.ofRows
private theorem box19941_28_gram351_left_eq : splitChild? row19941Orientation.signs box19941_28_gram351_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram351_left := by decide +kernel

private def box19941_28_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram351_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram351_right : Option (Grid 12) := box19941_28_gram351_rightRows.map Grid.ofRows
private theorem box19941_28_gram351_right_eq : splitChild? row19941Orientation.signs box19941_28_gram351_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram351_right := by decide +kernel

private def box19941_28_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram351_left.bind (run row19941Orientation.signs 32 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671b74174bab6a7a67464b1b7a1b671b74174bab6a7b741612074ba6052653250b140b1b74174ba63b86175b073b6716571b741703175ba74ba71ba70b481b3b731))).map Grid.toRows)
private def box19941_28_gram352_run0 : Option (Grid 12) := box19941_28_gram352_run0Rows.map Grid.ofRows
private theorem box19941_28_gram352_run0_eq : (box19941_28_gram351_left.bind (run row19941Orientation.signs 32 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671b74174bab6a7a67464b1b7a1b671b74174bab6a7b741612074ba6052653250b140b1b74174ba63b86175b073b6716571b741703175ba74ba71ba70b481b3b731)) = box19941_28_gram352_run0 := by decide +kernel

private def box19941_28_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram352_run0.bind (run row19941Orientation.signs 32 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671))).map Grid.toRows)
private def box19941_28_gram352_run32 : Option (Grid 12) := box19941_28_gram352_run32Rows.map Grid.ofRows
private theorem box19941_28_gram352_run32_eq : (box19941_28_gram352_run0.bind (run row19941Orientation.signs 32 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671)) = box19941_28_gram352_run32 := by decide +kernel

private def box19941_28_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram352_run32.bind (run row19941Orientation.signs 26 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b1))).map Grid.toRows)
private def box19941_28_gram352_run64 : Option (Grid 12) := box19941_28_gram352_run64Rows.map Grid.ofRows
private theorem box19941_28_gram352_run64_eq : (box19941_28_gram352_run32.bind (run row19941Orientation.signs 26 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b1)) = box19941_28_gram352_run64 := by decide +kernel

private theorem box19941_28_gram352_run : box19941_28_gram351_left.bind (run row19941Orientation.signs 90 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671b74174bab6a7a67464b1b7a1b671b74174bab6a7b741612074ba6052653250b140b1b74174ba63b86175b073b6716571b741703175ba74ba71ba70b481b3b731) = box19941_28_gram352_run64 :=
  run_from_eq row19941Orientation.signs 32 58 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671b74174bab6a7a67464b1b7a1b671b74174bab6a7b741612074ba6052653250b140b1b74174ba63b86175b073b6716571b741703175ba74ba71ba70b481b3b731 box19941_28_gram352_run0_eq (run_from_eq row19941Orientation.signs 32 26 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671 box19941_28_gram352_run32_eq (box19941_28_gram352_run64_eq))

def box19941_28_gram352 : Tree 12 := .close 90 0x90626052653290b150b1b0a1b981a081a190819091806370a940a096a07670946094a974a67491749074a8b381738073906264b192b1b6719761b251b741904161b02130321074bab6a721b5b26561b460b4b974a6749174b671b74164b061b074baa3b7b6a797b491a4a974a67487b364b1b671b74174bab6a7a67464b1b7a1b671b74174bab6a7b741612074ba6052653250b140b1b74174ba63b86175b073b6716571b741703175ba74ba71ba70b481b3b731
private theorem box19941_28_gram352_checked : box19941_28_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram351_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram352_run (by decide +kernel)

private def box19941_28_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram351_right.bind (run row19941Orientation.signs 12 0x5362653253b13250531050b16571b031b073708187b381b3))).map Grid.toRows)
private def box19941_28_gram353_run0 : Option (Grid 12) := box19941_28_gram353_run0Rows.map Grid.ofRows
private theorem box19941_28_gram353_run0_eq : (box19941_28_gram351_right.bind (run row19941Orientation.signs 12 0x5362653253b13250531050b16571b031b073708187b381b3)) = box19941_28_gram353_run0 := by decide +kernel

private theorem box19941_28_gram353_run : box19941_28_gram351_right.bind (run row19941Orientation.signs 12 0x5362653253b13250531050b16571b031b073708187b381b3) = box19941_28_gram353_run0 :=
  box19941_28_gram353_run0_eq

def box19941_28_gram353 : Tree 12 := .close 12 0x5362653253b13250531050b16571b031b073708187b381b3
private theorem box19941_28_gram353_checked : box19941_28_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram351_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram353_run (by decide +kernel)

def box19941_28_gram351 : Tree 12 := .split 6 0xa5b174ba71baa1b4b051b731 3 11 (-107688636678230) box19941_28_gram352 box19941_28_gram353
private theorem box19941_28_gram351_checked : box19941_28_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram350_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram351_run box19941_28_gram351_left_eq box19941_28_gram351_right_eq box19941_28_gram352_checked box19941_28_gram353_checked

private def box19941_28_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram350_right.bind (run row19941Orientation.signs 18 0x6532657163206120605250b1b073703170b475ba74ba71baa5b4a1b454b1b251b051b731))).map Grid.toRows)
private def box19941_28_gram354_run0 : Option (Grid 12) := box19941_28_gram354_run0Rows.map Grid.ofRows
private theorem box19941_28_gram354_run0_eq : (box19941_28_gram350_right.bind (run row19941Orientation.signs 18 0x6532657163206120605250b1b073703170b475ba74ba71baa5b4a1b454b1b251b051b731)) = box19941_28_gram354_run0 := by decide +kernel

private theorem box19941_28_gram354_run : box19941_28_gram350_right.bind (run row19941Orientation.signs 18 0x6532657163206120605250b1b073703170b475ba74ba71baa5b4a1b454b1b251b051b731) = box19941_28_gram354_run0 :=
  box19941_28_gram354_run0_eq

private def box19941_28_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram354_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram354_left : Option (Grid 12) := box19941_28_gram354_leftRows.map Grid.ofRows
private theorem box19941_28_gram354_left_eq : splitChild? row19941Orientation.signs box19941_28_gram354_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram354_left := by decide +kernel

private def box19941_28_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram354_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram354_right : Option (Grid 12) := box19941_28_gram354_rightRows.map Grid.ofRows
private theorem box19941_28_gram354_right_eq : splitChild? row19941Orientation.signs box19941_28_gram354_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram354_right := by decide +kernel

private def box19941_28_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram354_left.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b74164b074bab6a791a4a974a67487b3b671b74164b074bab74174bab6a7a6536532b671b7416320612074ba8173605250b140b1b74174ba87b381b3b073a3b1b731))).map Grid.toRows)
private def box19941_28_gram355_run0 : Option (Grid 12) := box19941_28_gram355_run0Rows.map Grid.ofRows
private theorem box19941_28_gram355_run0_eq : (box19941_28_gram354_left.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b74164b074bab6a791a4a974a67487b3b671b74164b074bab74174bab6a7a6536532b671b7416320612074ba8173605250b140b1b74174ba87b381b3b073a3b1b731)) = box19941_28_gram355_run0 := by decide +kernel

private def box19941_28_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_run0.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b741))).map Grid.toRows)
private def box19941_28_gram355_run32 : Option (Grid 12) := box19941_28_gram355_run32Rows.map Grid.ofRows
private theorem box19941_28_gram355_run32_eq : (box19941_28_gram355_run0.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b741)) = box19941_28_gram355_run32 := by decide +kernel

private def box19941_28_gram355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_run32.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081))).map Grid.toRows)
private def box19941_28_gram355_run64 : Option (Grid 12) := box19941_28_gram355_run64Rows.map Grid.ofRows
private theorem box19941_28_gram355_run64_eq : (box19941_28_gram355_run32.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081)) = box19941_28_gram355_run64 := by decide +kernel

private def box19941_28_gram355_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_run64.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741))).map Grid.toRows)
private def box19941_28_gram355_run96 : Option (Grid 12) := box19941_28_gram355_run96Rows.map Grid.ofRows
private theorem box19941_28_gram355_run96_eq : (box19941_28_gram355_run64.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741)) = box19941_28_gram355_run96 := by decide +kernel

private def box19941_28_gram355_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_run96.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4))).map Grid.toRows)
private def box19941_28_gram355_run128 : Option (Grid 12) := box19941_28_gram355_run128Rows.map Grid.ofRows
private theorem box19941_28_gram355_run128_eq : (box19941_28_gram355_run96.bind (run row19941Orientation.signs 32 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4)) = box19941_28_gram355_run128 := by decide +kernel

private def box19941_28_gram355_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_run128.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_28_gram355_run160 : Option (Grid 12) := box19941_28_gram355_run160Rows.map Grid.ofRows
private theorem box19941_28_gram355_run160_eq : (box19941_28_gram355_run128.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_28_gram355_run160 := by decide +kernel

private theorem box19941_28_gram355_run : box19941_28_gram354_left.bind (run row19941Orientation.signs 161 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b74164b074bab6a791a4a974a67487b3b671b74164b074bab74174bab6a7a6536532b671b7416320612074ba8173605250b140b1b74174ba87b381b3b073a3b1b731) = box19941_28_gram355_run160 :=
  run_from_eq row19941Orientation.signs 32 129 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b74164b074bab6a791a4a974a67487b3b671b74164b074bab74174bab6a7a6536532b671b7416320612074ba8173605250b140b1b74174ba87b381b3b073a3b1b731 box19941_28_gram355_run0_eq (run_from_eq row19941Orientation.signs 32 97 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b741 box19941_28_gram355_run32_eq (run_from_eq row19941Orientation.signs 32 65 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081 box19941_28_gram355_run64_eq (run_from_eq row19941Orientation.signs 32 33 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741 box19941_28_gram355_run96_eq (run_from_eq row19941Orientation.signs 32 1 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4 box19941_28_gram355_run128_eq (box19941_28_gram355_run160_eq)))))

private def box19941_28_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram355_run160 0 0 4 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram355_left : Option (Grid 12) := box19941_28_gram355_leftRows.map Grid.ofRows
private theorem box19941_28_gram355_left_eq : splitChild? row19941Orientation.signs box19941_28_gram355_run160 0 0 4 11 (85142843986937) false = box19941_28_gram355_left := by decide +kernel

private def box19941_28_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram355_run160 0 0 4 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram355_right : Option (Grid 12) := box19941_28_gram355_rightRows.map Grid.ofRows
private theorem box19941_28_gram355_right_eq : splitChild? row19941Orientation.signs box19941_28_gram355_run160 0 0 4 11 (85142843986937) true = box19941_28_gram355_right := by decide +kernel

private def box19941_28_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_left.bind (run row19941Orientation.signs 8 0xb08484b1b0918091b981408184908190))).map Grid.toRows)
private def box19941_28_gram356_run0 : Option (Grid 12) := box19941_28_gram356_run0Rows.map Grid.ofRows
private theorem box19941_28_gram356_run0_eq : (box19941_28_gram355_left.bind (run row19941Orientation.signs 8 0xb08484b1b0918091b981408184908190)) = box19941_28_gram356_run0 := by decide +kernel

private theorem box19941_28_gram356_run : box19941_28_gram355_left.bind (run row19941Orientation.signs 8 0xb08484b1b0918091b981408184908190) = box19941_28_gram356_run0 :=
  box19941_28_gram356_run0_eq

def box19941_28_gram356 : Tree 12 := .close 8 0xb08484b1b0918091b981408184908190
private theorem box19941_28_gram356_checked : box19941_28_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram355_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram356_run (by decide +kernel)

private def box19941_28_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram355_right.bind (run row19941Orientation.signs 32 0xa076a675a5b475b4a0b4b7a4a09470946094907490626052653254b1b091b9816081408192617531502163b08690849074908190719091806180974021303210))).map Grid.toRows)
private def box19941_28_gram357_run0 : Option (Grid 12) := box19941_28_gram357_run0Rows.map Grid.ofRows
private theorem box19941_28_gram357_run0_eq : (box19941_28_gram355_right.bind (run row19941Orientation.signs 32 0xa076a675a5b475b4a0b4b7a4a09470946094907490626052653254b1b091b9816081408192617531502163b08690849074908190719091806180974021303210)) = box19941_28_gram357_run0 := by decide +kernel

private theorem box19941_28_gram357_run : box19941_28_gram355_right.bind (run row19941Orientation.signs 32 0xa076a675a5b475b4a0b4b7a4a09470946094907490626052653254b1b091b9816081408192617531502163b08690849074908190719091806180974021303210) = box19941_28_gram357_run0 :=
  box19941_28_gram357_run0_eq

def box19941_28_gram357 : Tree 12 := .close 32 0xa076a675a5b475b4a0b4b7a4a09470946094907490626052653254b1b091b9816081408192617531502163b08690849074908190719091806180974021303210
private theorem box19941_28_gram357_checked : box19941_28_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram355_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram357_run (by decide +kernel)

def box19941_28_gram355 : Tree 12 := .split 161 0x74ba64974097219661b47094609491749074807390626152653292b140b1b6918691b091b74163b0749064908190b980918061806370974074bab6a7a076b26561b4709460949174907487b380739062653263b192b1b69186919761b741b980618074bab26561b460949174907487b380739062653264b192b18691b6719761b741b980618074bab26561b460949174907487b38073906264b192b18691b6719761b741618074ba63b8b26561b46094b974917487b38073906264b192b186919081b6719761b741618074bab6a786a7b26561b460b4b974a674917487b380739781b671b741904164b0618074bab6a786a7a6749174a8b387b380739781b671b74164b074bab6a791a4a974a67487b3b671b74164b074bab74174bab6a7a6536532b671b7416320612074ba8173605250b140b1b74174ba87b381b3b073a3b1b731 4 11 (85142843986937) box19941_28_gram356 box19941_28_gram357
private theorem box19941_28_gram355_checked : box19941_28_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram355_run box19941_28_gram355_left_eq box19941_28_gram355_right_eq box19941_28_gram356_checked box19941_28_gram357_checked

private def box19941_28_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram354_right.bind (run row19941Orientation.signs 8 0x75b4612074ba605250b1b73081b3b073))).map Grid.toRows)
private def box19941_28_gram358_run0 : Option (Grid 12) := box19941_28_gram358_run0Rows.map Grid.ofRows
private theorem box19941_28_gram358_run0_eq : (box19941_28_gram354_right.bind (run row19941Orientation.signs 8 0x75b4612074ba605250b1b73081b3b073)) = box19941_28_gram358_run0 := by decide +kernel

private theorem box19941_28_gram358_run : box19941_28_gram354_right.bind (run row19941Orientation.signs 8 0x75b4612074ba605250b1b73081b3b073) = box19941_28_gram358_run0 :=
  box19941_28_gram358_run0_eq

private def box19941_28_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram358_run0 0 0 4 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram358_left : Option (Grid 12) := box19941_28_gram358_leftRows.map Grid.ofRows
private theorem box19941_28_gram358_left_eq : splitChild? row19941Orientation.signs box19941_28_gram358_run0 0 0 4 11 (85142843986937) false = box19941_28_gram358_left := by decide +kernel

private def box19941_28_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram358_run0 0 0 4 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram358_right : Option (Grid 12) := box19941_28_gram358_rightRows.map Grid.ofRows
private theorem box19941_28_gram358_right_eq : splitChild? row19941Orientation.signs box19941_28_gram358_run0 0 0 4 11 (85142843986937) true = box19941_28_gram358_right := by decide +kernel

private def box19941_28_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram358_left.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b364b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab6a7b74174bab74174bab74174bab74174bab74174baa671b741703174ba71baa1b4b75454b140b1))).map Grid.toRows)
private def box19941_28_gram359_run0 : Option (Grid 12) := box19941_28_gram359_run0Rows.map Grid.ofRows
private theorem box19941_28_gram359_run0_eq : (box19941_28_gram358_left.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b364b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab6a7b74174bab74174bab74174bab74174bab74174baa671b741703174ba71baa1b4b75454b140b1)) = box19941_28_gram359_run0 := by decide +kernel

private def box19941_28_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram359_run0.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b3))).map Grid.toRows)
private def box19941_28_gram359_run32 : Option (Grid 12) := box19941_28_gram359_run32Rows.map Grid.ofRows
private theorem box19941_28_gram359_run32_eq : (box19941_28_gram359_run0.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b3)) = box19941_28_gram359_run32 := by decide +kernel

private def box19941_28_gram359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram359_run32.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094))).map Grid.toRows)
private def box19941_28_gram359_run64 : Option (Grid 12) := box19941_28_gram359_run64Rows.map Grid.ofRows
private theorem box19941_28_gram359_run64_eq : (box19941_28_gram359_run32.bind (run row19941Orientation.signs 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094)) = box19941_28_gram359_run64 := by decide +kernel

private theorem box19941_28_gram359_run : box19941_28_gram358_left.bind (run row19941Orientation.signs 96 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b364b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab6a7b74174bab74174bab74174bab74174bab74174baa671b741703174ba71baa1b4b75454b140b1) = box19941_28_gram359_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b364b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab6a7b74174bab74174bab74174bab74174bab74174baa671b741703174ba71baa1b4b75454b140b1 box19941_28_gram359_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b3 box19941_28_gram359_run32_eq (box19941_28_gram359_run64_eq))

private def box19941_28_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram359_run64 0 0 1 11 (90779292159760) false).map Grid.toRows)
private def box19941_28_gram359_left : Option (Grid 12) := box19941_28_gram359_leftRows.map Grid.ofRows
private theorem box19941_28_gram359_left_eq : splitChild? row19941Orientation.signs box19941_28_gram359_run64 0 0 1 11 (90779292159760) false = box19941_28_gram359_left := by decide +kernel

private def box19941_28_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram359_run64 0 0 1 11 (90779292159760) true).map Grid.toRows)
private def box19941_28_gram359_right : Option (Grid 12) := box19941_28_gram359_rightRows.map Grid.ofRows
private theorem box19941_28_gram359_right_eq : splitChild? row19941Orientation.signs box19941_28_gram359_run64 0 0 1 11 (90779292159760) true = box19941_28_gram359_right := by decide +kernel

private def box19941_28_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram359_left.bind (run row19941Orientation.signs 7 0xa971a961a65191b0719097406120))).map Grid.toRows)
private def box19941_28_gram360_run0 : Option (Grid 12) := box19941_28_gram360_run0Rows.map Grid.ofRows
private theorem box19941_28_gram360_run0_eq : (box19941_28_gram359_left.bind (run row19941Orientation.signs 7 0xa971a961a65191b0719097406120)) = box19941_28_gram360_run0 := by decide +kernel

private theorem box19941_28_gram360_run : box19941_28_gram359_left.bind (run row19941Orientation.signs 7 0xa971a961a65191b0719097406120) = box19941_28_gram360_run0 :=
  box19941_28_gram360_run0_eq

def box19941_28_gram360 : Tree 12 := .close 7 0xa971a961a65191b0719097406120
private theorem box19941_28_gram360_checked : box19941_28_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram359_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram360_run (by decide +kernel)

private def box19941_28_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram359_right.bind (run row19941Orientation.signs 8 0xa971a961a65191b07190b98097406120))).map Grid.toRows)
private def box19941_28_gram361_run0 : Option (Grid 12) := box19941_28_gram361_run0Rows.map Grid.ofRows
private theorem box19941_28_gram361_run0_eq : (box19941_28_gram359_right.bind (run row19941Orientation.signs 8 0xa971a961a65191b07190b98097406120)) = box19941_28_gram361_run0 := by decide +kernel

private theorem box19941_28_gram361_run : box19941_28_gram359_right.bind (run row19941Orientation.signs 8 0xa971a961a65191b07190b98097406120) = box19941_28_gram361_run0 :=
  box19941_28_gram361_run0_eq

def box19941_28_gram361 : Tree 12 := .close 8 0xa971a961a65191b07190b98097406120
private theorem box19941_28_gram361_checked : box19941_28_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram359_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram361_run (by decide +kernel)

def box19941_28_gram359 : Tree 12 := .split 96 0x74ba61ba219661b460b47094917490748073b063b653536290626152653264b192b1b691b251b74163b0b9806370b940974021306120321074bab6a721b56094a6749174907487b38073b253906292b190819761b7419041612074bab26561b460b4b974917487b39781b671b74164b0612074bab6a760b491a4a974a67487b364b1b7a1b671b74174bab6a761b4a67464b1b671b74174bab6a7b74174bab74174bab74174bab74174bab74174baa671b741703174ba71baa1b4b75454b140b1 1 11 (90779292159760) box19941_28_gram360 box19941_28_gram361
private theorem box19941_28_gram359_checked : box19941_28_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram358_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram359_run box19941_28_gram359_left_eq box19941_28_gram359_right_eq box19941_28_gram360_checked box19941_28_gram361_checked

private def box19941_28_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram358_right.bind (run row19941Orientation.signs 26 0xb64164b0b6a764a761a7a67575b461526532a6b1b671b7417541637074bab6a76175b7a175a1a671703171baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_28_gram362_run0 : Option (Grid 12) := box19941_28_gram362_run0Rows.map Grid.ofRows
private theorem box19941_28_gram362_run0_eq : (box19941_28_gram358_right.bind (run row19941Orientation.signs 26 0xb64164b0b6a764a761a7a67575b461526532a6b1b671b7417541637074bab6a76175b7a175a1a671703171baa5b4a1b454b140b1)) = box19941_28_gram362_run0 := by decide +kernel

private theorem box19941_28_gram362_run : box19941_28_gram358_right.bind (run row19941Orientation.signs 26 0xb64164b0b6a764a761a7a67575b461526532a6b1b671b7417541637074bab6a76175b7a175a1a671703171baa5b4a1b454b140b1) = box19941_28_gram362_run0 :=
  box19941_28_gram362_run0_eq

def box19941_28_gram362 : Tree 12 := .close 26 0xb64164b0b6a764a761a7a67575b461526532a6b1b671b7417541637074bab6a76175b7a175a1a671703171baa5b4a1b454b140b1
private theorem box19941_28_gram362_checked : box19941_28_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram362_run (by decide +kernel)

def box19941_28_gram358 : Tree 12 := .split 8 0x75b4612074ba605250b1b73081b3b073 4 11 (85142843986937) box19941_28_gram359 box19941_28_gram362
private theorem box19941_28_gram358_checked : box19941_28_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram354_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram358_run box19941_28_gram358_left_eq box19941_28_gram358_right_eq box19941_28_gram359_checked box19941_28_gram362_checked

def box19941_28_gram354 : Tree 12 := .split 18 0x6532657163206120605250b1b073703170b475ba74ba71baa5b4a1b454b1b251b051b731 3 11 (-107688636678230) box19941_28_gram355 box19941_28_gram358
private theorem box19941_28_gram354_checked : box19941_28_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram350_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram354_run box19941_28_gram354_left_eq box19941_28_gram354_right_eq box19941_28_gram355_checked box19941_28_gram358_checked

def box19941_28_gram350 : Tree 12 := .split 1 0xa9b4 1 11 (85142843986937) box19941_28_gram351 box19941_28_gram354
private theorem box19941_28_gram350_checked : box19941_28_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram350_run box19941_28_gram350_left_eq box19941_28_gram350_right_eq box19941_28_gram351_checked box19941_28_gram354_checked

private def box19941_28_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram349_right.bind (run row19941Orientation.signs 12 0xba71b741a1b471b4b47174bab7a1b74174bab74174baa1b4))).map Grid.toRows)
private def box19941_28_gram363_run0 : Option (Grid 12) := box19941_28_gram363_run0Rows.map Grid.ofRows
private theorem box19941_28_gram363_run0_eq : (box19941_28_gram349_right.bind (run row19941Orientation.signs 12 0xba71b741a1b471b4b47174bab7a1b74174bab74174baa1b4)) = box19941_28_gram363_run0 := by decide +kernel

private theorem box19941_28_gram363_run : box19941_28_gram349_right.bind (run row19941Orientation.signs 12 0xba71b741a1b471b4b47174bab7a1b74174bab74174baa1b4) = box19941_28_gram363_run0 :=
  box19941_28_gram363_run0_eq

def box19941_28_gram363 : Tree 12 := .close 12 0xba71b741a1b471b4b47174bab7a1b74174bab74174baa1b4
private theorem box19941_28_gram363_checked : box19941_28_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram349_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram363_run (by decide +kernel)

def box19941_28_gram349 : Tree 12 := .split 1 0xb731 4 11 (96415740332583) box19941_28_gram350 box19941_28_gram363
private theorem box19941_28_gram349_checked : box19941_28_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram348_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram349_run box19941_28_gram349_left_eq box19941_28_gram349_right_eq box19941_28_gram350_checked box19941_28_gram363_checked

private def box19941_28_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram348_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_28_gram364_run0 : Option (Grid 12) := box19941_28_gram364_run0Rows.map Grid.ofRows
private theorem box19941_28_gram364_run0_eq : (box19941_28_gram348_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_28_gram364_run0 := by decide +kernel

private theorem box19941_28_gram364_run : box19941_28_gram348_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_28_gram364_run0 :=
  box19941_28_gram364_run0_eq

private def box19941_28_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_run0 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram364_left : Option (Grid 12) := box19941_28_gram364_leftRows.map Grid.ofRows
private theorem box19941_28_gram364_left_eq : splitChild? row19941Orientation.signs box19941_28_gram364_run0 0 0 4 11 (96415740332583) false = box19941_28_gram364_left := by decide +kernel

private def box19941_28_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_run0 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram364_right : Option (Grid 12) := box19941_28_gram364_rightRows.map Grid.ofRows
private theorem box19941_28_gram364_right_eq : splitChild? row19941Orientation.signs box19941_28_gram364_run0 0 0 4 11 (96415740332583) true = box19941_28_gram364_right := by decide +kernel

private theorem box19941_28_gram365_run : box19941_28_gram364_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram364_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram364_left

private def box19941_28_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_left 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram365_left : Option (Grid 12) := box19941_28_gram365_leftRows.map Grid.ofRows
private theorem box19941_28_gram365_left_eq : splitChild? row19941Orientation.signs box19941_28_gram364_left 0 0 1 11 (85142843986937) false = box19941_28_gram365_left := by decide +kernel

private def box19941_28_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_left 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram365_right : Option (Grid 12) := box19941_28_gram365_rightRows.map Grid.ofRows
private theorem box19941_28_gram365_right_eq : splitChild? row19941Orientation.signs box19941_28_gram364_left 0 0 1 11 (85142843986937) true = box19941_28_gram365_right := by decide +kernel

private def box19941_28_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram365_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram366_run0 : Option (Grid 12) := box19941_28_gram366_run0Rows.map Grid.ofRows
private theorem box19941_28_gram366_run0_eq : (box19941_28_gram365_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram366_run0 := by decide +kernel

private theorem box19941_28_gram366_run : box19941_28_gram365_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram366_run0 :=
  box19941_28_gram366_run0_eq

def box19941_28_gram366 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram366_checked : box19941_28_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram365_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram366_run (by decide +kernel)

private def box19941_28_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram365_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_28_gram367_run0 : Option (Grid 12) := box19941_28_gram367_run0Rows.map Grid.ofRows
private theorem box19941_28_gram367_run0_eq : (box19941_28_gram365_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_28_gram367_run0 := by decide +kernel

private theorem box19941_28_gram367_run : box19941_28_gram365_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_28_gram367_run0 :=
  box19941_28_gram367_run0_eq

def box19941_28_gram367 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_28_gram367_checked : box19941_28_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram365_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram367_run (by decide +kernel)

def box19941_28_gram365 : Tree 12 := .split 0 0x0 1 11 (85142843986937) box19941_28_gram366 box19941_28_gram367
private theorem box19941_28_gram365_checked : box19941_28_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram364_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram365_run box19941_28_gram365_left_eq box19941_28_gram365_right_eq box19941_28_gram366_checked box19941_28_gram367_checked

private theorem box19941_28_gram368_run : box19941_28_gram364_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram364_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram364_right

private def box19941_28_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_right 0 0 1 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram368_left : Option (Grid 12) := box19941_28_gram368_leftRows.map Grid.ofRows
private theorem box19941_28_gram368_left_eq : splitChild? row19941Orientation.signs box19941_28_gram364_right 0 0 1 11 (85142843986937) false = box19941_28_gram368_left := by decide +kernel

private def box19941_28_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram364_right 0 0 1 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram368_right : Option (Grid 12) := box19941_28_gram368_rightRows.map Grid.ofRows
private theorem box19941_28_gram368_right_eq : splitChild? row19941Orientation.signs box19941_28_gram364_right 0 0 1 11 (85142843986937) true = box19941_28_gram368_right := by decide +kernel

private def box19941_28_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram368_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram369_run0 : Option (Grid 12) := box19941_28_gram369_run0Rows.map Grid.ofRows
private theorem box19941_28_gram369_run0_eq : (box19941_28_gram368_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram369_run0 := by decide +kernel

private theorem box19941_28_gram369_run : box19941_28_gram368_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram369_run0 :=
  box19941_28_gram369_run0_eq

def box19941_28_gram369 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram369_checked : box19941_28_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram369_run (by decide +kernel)

private def box19941_28_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram368_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_28_gram370_run0 : Option (Grid 12) := box19941_28_gram370_run0Rows.map Grid.ofRows
private theorem box19941_28_gram370_run0_eq : (box19941_28_gram368_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_28_gram370_run0 := by decide +kernel

private theorem box19941_28_gram370_run : box19941_28_gram368_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_28_gram370_run0 :=
  box19941_28_gram370_run0_eq

def box19941_28_gram370 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_28_gram370_checked : box19941_28_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram370_run (by decide +kernel)

def box19941_28_gram368 : Tree 12 := .split 0 0x0 1 11 (85142843986937) box19941_28_gram369 box19941_28_gram370
private theorem box19941_28_gram368_checked : box19941_28_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram368_run box19941_28_gram368_left_eq box19941_28_gram368_right_eq box19941_28_gram369_checked box19941_28_gram370_checked

def box19941_28_gram364 : Tree 12 := .split 1 0xb083 4 11 (96415740332583) box19941_28_gram365 box19941_28_gram368
private theorem box19941_28_gram364_checked : box19941_28_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram364_run box19941_28_gram364_left_eq box19941_28_gram364_right_eq box19941_28_gram365_checked box19941_28_gram368_checked

def box19941_28_gram348 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram349 box19941_28_gram364
theorem box19941_28_gram348_checked : box19941_28_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram347_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram348_run box19941_28_gram348_left_eq box19941_28_gram348_right_eq box19941_28_gram349_checked box19941_28_gram364_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
