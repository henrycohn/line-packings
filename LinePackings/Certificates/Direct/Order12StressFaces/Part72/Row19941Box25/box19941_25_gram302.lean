module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram288_right.bind (run row19941Orientation.signs 8 0xa3414351a251a5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_25_gram302_run0 : Option (Grid 12) := box19941_25_gram302_run0Rows.map Grid.ofRows
private theorem box19941_25_gram302_run0_eq : (box19941_25_gram288_right.bind (run row19941Orientation.signs 8 0xa3414351a251a5b4a1b454b1b051b731)) = box19941_25_gram302_run0 := by decide +kernel

private theorem box19941_25_gram302_run : box19941_25_gram288_right.bind (run row19941Orientation.signs 8 0xa3414351a251a5b4a1b454b1b051b731) = box19941_25_gram302_run0 :=
  box19941_25_gram302_run0_eq

private def box19941_25_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram302_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram302_left : Option (Grid 12) := box19941_25_gram302_leftRows.map Grid.ofRows
private theorem box19941_25_gram302_left_eq : splitChild? row19941Orientation.signs box19941_25_gram302_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram302_left := by decide +kernel

private def box19941_25_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram302_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram302_right : Option (Grid 12) := box19941_25_gram302_rightRows.map Grid.ofRows
private theorem box19941_25_gram302_right_eq : splitChild? row19941Orientation.signs box19941_25_gram302_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram302_right := by decide +kernel

private def box19941_25_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram302_left.bind (run row19941Orientation.signs 14 0x615360526532652063208073605250b170b3b073708187b381b3b731))).map Grid.toRows)
private def box19941_25_gram303_run0 : Option (Grid 12) := box19941_25_gram303_run0Rows.map Grid.ofRows
private theorem box19941_25_gram303_run0_eq : (box19941_25_gram302_left.bind (run row19941Orientation.signs 14 0x615360526532652063208073605250b170b3b073708187b381b3b731)) = box19941_25_gram303_run0 := by decide +kernel

private theorem box19941_25_gram303_run : box19941_25_gram302_left.bind (run row19941Orientation.signs 14 0x615360526532652063208073605250b170b3b073708187b381b3b731) = box19941_25_gram303_run0 :=
  box19941_25_gram303_run0_eq

private def box19941_25_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram303_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram303_left : Option (Grid 12) := box19941_25_gram303_leftRows.map Grid.ofRows
private theorem box19941_25_gram303_left_eq : splitChild? row19941Orientation.signs box19941_25_gram303_run0 0 0 4 11 (61157902896870) false = box19941_25_gram303_left := by decide +kernel

private def box19941_25_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram303_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram303_right : Option (Grid 12) := box19941_25_gram303_rightRows.map Grid.ofRows
private theorem box19941_25_gram303_right_eq : splitChild? row19941Orientation.signs box19941_25_gram303_run0 0 0 4 11 (61157902896870) true = box19941_25_gram303_right := by decide +kernel

private def box19941_25_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram303_left.bind (run row19941Orientation.signs 13 0xa341403184b0b6a7a6534351a051a341403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram304_run0 : Option (Grid 12) := box19941_25_gram304_run0Rows.map Grid.ofRows
private theorem box19941_25_gram304_run0_eq : (box19941_25_gram303_left.bind (run row19941Orientation.signs 13 0xa341403184b0b6a7a6534351a051a341403143baa5b4a1b454b1)) = box19941_25_gram304_run0 := by decide +kernel

private theorem box19941_25_gram304_run : box19941_25_gram303_left.bind (run row19941Orientation.signs 13 0xa341403184b0b6a7a6534351a051a341403143baa5b4a1b454b1) = box19941_25_gram304_run0 :=
  box19941_25_gram304_run0_eq

private def box19941_25_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram304_run0 0 0 1 11 (89510335018364) false).map Grid.toRows)
private def box19941_25_gram304_left : Option (Grid 12) := box19941_25_gram304_leftRows.map Grid.ofRows
private theorem box19941_25_gram304_left_eq : splitChild? row19941Orientation.signs box19941_25_gram304_run0 0 0 1 11 (89510335018364) false = box19941_25_gram304_left := by decide +kernel

private def box19941_25_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram304_run0 0 0 1 11 (89510335018364) true).map Grid.toRows)
private def box19941_25_gram304_right : Option (Grid 12) := box19941_25_gram304_rightRows.map Grid.ofRows
private theorem box19941_25_gram304_right_eq : splitChild? row19941Orientation.signs box19941_25_gram304_run0 0 0 1 11 (89510335018364) true = box19941_25_gram304_right := by decide +kernel

private def box19941_25_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram304_left.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b421303210b6a7215384b0a63021306320321060b42153b671a341403121306120321043ba60b4817380732153b6714351a051534171bab6a7a5b4a1b487b3605254b150b1b051b731a63063206120))).map Grid.toRows)
private def box19941_25_gram305_run0 : Option (Grid 12) := box19941_25_gram305_run0Rows.map Grid.ofRows
private theorem box19941_25_gram305_run0_eq : (box19941_25_gram304_left.bind (run row19941Orientation.signs 32 0xb6a72153a63021306320321060b421303210b6a7215384b0a63021306320321060b42153b671a341403121306120321043ba60b4817380732153b6714351a051534171bab6a7a5b4a1b487b3605254b150b1b051b731a63063206120)) = box19941_25_gram305_run0 := by decide +kernel

private def box19941_25_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram305_run0.bind (run row19941Orientation.signs 14 0xb6a72153a63021306320321060b421303210b6a7215384b0a6302130))).map Grid.toRows)
private def box19941_25_gram305_run32 : Option (Grid 12) := box19941_25_gram305_run32Rows.map Grid.ofRows
private theorem box19941_25_gram305_run32_eq : (box19941_25_gram305_run0.bind (run row19941Orientation.signs 14 0xb6a72153a63021306320321060b421303210b6a7215384b0a6302130)) = box19941_25_gram305_run32 := by decide +kernel

private theorem box19941_25_gram305_run : box19941_25_gram304_left.bind (run row19941Orientation.signs 46 0xb6a72153a63021306320321060b421303210b6a7215384b0a63021306320321060b42153b671a341403121306120321043ba60b4817380732153b6714351a051534171bab6a7a5b4a1b487b3605254b150b1b051b731a63063206120) = box19941_25_gram305_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xb6a72153a63021306320321060b421303210b6a7215384b0a63021306320321060b42153b671a341403121306120321043ba60b4817380732153b6714351a051534171bab6a7a5b4a1b487b3605254b150b1b051b731a63063206120 box19941_25_gram305_run0_eq (box19941_25_gram305_run32_eq)

private def box19941_25_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram305_run32 0 0 3 11 (-112192280715561) false).map Grid.toRows)
private def box19941_25_gram305_left : Option (Grid 12) := box19941_25_gram305_leftRows.map Grid.ofRows
private theorem box19941_25_gram305_left_eq : splitChild? row19941Orientation.signs box19941_25_gram305_run32 0 0 3 11 (-112192280715561) false = box19941_25_gram305_left := by decide +kernel

private def box19941_25_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram305_run32 0 0 3 11 (-112192280715561) true).map Grid.toRows)
private def box19941_25_gram305_right : Option (Grid 12) := box19941_25_gram305_rightRows.map Grid.ofRows
private theorem box19941_25_gram305_right_eq : splitChild? row19941Orientation.signs box19941_25_gram305_run32 0 0 3 11 (-112192280715561) true = box19941_25_gram305_right := by decide +kernel

private def box19941_25_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram305_left.bind (run row19941Orientation.signs 31 0x80949062927197617261904184b06180726061b460b486949184b654817380736052653263b150b1978184b064b0612071bab6a787b381b370b3b073b731))).map Grid.toRows)
private def box19941_25_gram306_run0 : Option (Grid 12) := box19941_25_gram306_run0Rows.map Grid.ofRows
private theorem box19941_25_gram306_run0_eq : (box19941_25_gram305_left.bind (run row19941Orientation.signs 31 0x80949062927197617261904184b06180726061b460b486949184b654817380736052653263b150b1978184b064b0612071bab6a787b381b370b3b073b731)) = box19941_25_gram306_run0 := by decide +kernel

private theorem box19941_25_gram306_run : box19941_25_gram305_left.bind (run row19941Orientation.signs 31 0x80949062927197617261904184b06180726061b460b486949184b654817380736052653263b150b1978184b064b0612071bab6a787b381b370b3b073b731) = box19941_25_gram306_run0 :=
  box19941_25_gram306_run0_eq

def box19941_25_gram306 : Tree 12 := .close 31 0x80949062927197617261904184b06180726061b460b486949184b654817380736052653263b150b1978184b064b0612071bab6a787b381b370b3b073b731
private theorem box19941_25_gram306_checked : box19941_25_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram305_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram306_run (by decide +kernel)

private def box19941_25_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram305_right.bind (run row19941Orientation.signs 32 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680b940213063203210907660b4869491848173807321536052653250b1978153419041403184b064b021306320321043ba918487b381b370b3b073215321303210))).map Grid.toRows)
private def box19941_25_gram307_run0 : Option (Grid 12) := box19941_25_gram307_run0Rows.map Grid.ofRows
private theorem box19941_25_gram307_run0_eq : (box19941_25_gram305_right.bind (run row19941Orientation.signs 32 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680b940213063203210907660b4869491848173807321536052653250b1978153419041403184b064b021306320321043ba918487b381b370b3b073215321303210)) = box19941_25_gram307_run0 := by decide +kernel

private def box19941_25_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram307_run0.bind (run row19941Orientation.signs 28 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680))).map Grid.toRows)
private def box19941_25_gram307_run32 : Option (Grid 12) := box19941_25_gram307_run32Rows.map Grid.ofRows
private theorem box19941_25_gram307_run32_eq : (box19941_25_gram307_run0.bind (run row19941Orientation.signs 28 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680)) = box19941_25_gram307_run32 := by decide +kernel

private theorem box19941_25_gram307_run : box19941_25_gram305_right.bind (run row19941Orientation.signs 60 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680b940213063203210907660b4869491848173807321536052653250b1978153419041403184b064b021306320321043ba918487b381b370b3b073215321303210) = box19941_25_gram307_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680b940213063203210907660b4869491848173807321536052653250b1978153419041403184b064b021306320321043ba918487b381b370b3b073215321303210 box19941_25_gram307_run0_eq (box19941_25_gram307_run32_eq)

def box19941_25_gram307 : Tree 12 := .close 60 0x31404098809490626052653292b1b25163b0b980b940b63021303210b26560b49184b654215390626052653292b1b25184b064b0b980b680b940213063203210907660b4869491848173807321536052653250b1978153419041403184b064b021306320321043ba918487b381b370b3b073215321303210
private theorem box19941_25_gram307_checked : box19941_25_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram305_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram307_run (by decide +kernel)

def box19941_25_gram305 : Tree 12 := .split 46 0xb6a72153a63021306320321060b421303210b6a7215384b0a63021306320321060b42153b671a341403121306120321043ba60b4817380732153b6714351a051534171bab6a7a5b4a1b487b3605254b150b1b051b731a63063206120 3 11 (-112192280715561) box19941_25_gram306 box19941_25_gram307
private theorem box19941_25_gram305_checked : box19941_25_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram305_run box19941_25_gram305_left_eq box19941_25_gram305_right_eq box19941_25_gram306_checked box19941_25_gram307_checked

private def box19941_25_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram304_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a34153419041403184b064b0a6306320612043ba71bab6a7a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b051b341b73164b0a630632061203210))).map Grid.toRows)
private def box19941_25_gram308_run0 : Option (Grid 12) := box19941_25_gram308_run0Rows.map Grid.ofRows
private theorem box19941_25_gram308_run0_eq : (box19941_25_gram304_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a34153419041403184b064b0a6306320612043ba71bab6a7a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b051b341b73164b0a630632061203210)) = box19941_25_gram308_run0 := by decide +kernel

private def box19941_25_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram308_run0.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a3415341))).map Grid.toRows)
private def box19941_25_gram308_run32 : Option (Grid 12) := box19941_25_gram308_run32Rows.map Grid.ofRows
private theorem box19941_25_gram308_run32_eq : (box19941_25_gram308_run0.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a3415341)) = box19941_25_gram308_run32 := by decide +kernel

private def box19941_25_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram308_run32.bind (run row19941Orientation.signs 24 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1))).map Grid.toRows)
private def box19941_25_gram308_run64 : Option (Grid 12) := box19941_25_gram308_run64Rows.map Grid.ofRows
private theorem box19941_25_gram308_run64_eq : (box19941_25_gram308_run32.bind (run row19941Orientation.signs 24 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1)) = box19941_25_gram308_run64 := by decide +kernel

private theorem box19941_25_gram308_run : box19941_25_gram304_right.bind (run row19941Orientation.signs 88 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a34153419041403184b064b0a6306320612043ba71bab6a7a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b051b341b73164b0a630632061203210) = box19941_25_gram308_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a34153419041403184b064b0a6306320612043ba71bab6a7a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b051b341b73164b0a630632061203210 box19941_25_gram308_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a3415341 box19941_25_gram308_run32_eq (box19941_25_gram308_run64_eq))

def box19941_25_gram308 : Tree 12 := .close 88 0x809480a3a063a65390626052653292b150b1403184b063b0b98043bab26560b49184b654a8b321539062653263b192b1b251b341a34153419041403184b064b0b980b94021306120321043bab6a7907660b49184b6548173b073807321536052653250b19781b6714351b341a34153419041403184b064b0a6306320612043ba71bab6a7a1b460b4918487b381b370b3b073605254b1a3b143b150b140b1b671b051b341b73164b0a630632061203210
private theorem box19941_25_gram308_checked : box19941_25_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram304_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram308_run (by decide +kernel)

def box19941_25_gram304 : Tree 12 := .split 13 0xa341403184b0b6a7a6534351a051a341403143baa5b4a1b454b1 1 11 (89510335018364) box19941_25_gram305 box19941_25_gram308
private theorem box19941_25_gram304_checked : box19941_25_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram303_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram304_run box19941_25_gram304_left_eq box19941_25_gram304_right_eq box19941_25_gram305_checked box19941_25_gram308_checked

private def box19941_25_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram303_right.bind (run row19941Orientation.signs 13 0xb6a78173a653a051a34184b075ba43ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_25_gram309_run0 : Option (Grid 12) := box19941_25_gram309_run0Rows.map Grid.ofRows
private theorem box19941_25_gram309_run0_eq : (box19941_25_gram303_right.bind (run row19941Orientation.signs 13 0xb6a78173a653a051a34184b075ba43ba71baa5b4a1b454b140b1)) = box19941_25_gram309_run0 := by decide +kernel

private theorem box19941_25_gram309_run : box19941_25_gram303_right.bind (run row19941Orientation.signs 13 0xb6a78173a653a051a34184b075ba43ba71baa5b4a1b454b140b1) = box19941_25_gram309_run0 :=
  box19941_25_gram309_run0_eq

private def box19941_25_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram309_run0 0 0 1 11 (89510335018364) false).map Grid.toRows)
private def box19941_25_gram309_left : Option (Grid 12) := box19941_25_gram309_leftRows.map Grid.ofRows
private theorem box19941_25_gram309_left_eq : splitChild? row19941Orientation.signs box19941_25_gram309_run0 0 0 1 11 (89510335018364) false = box19941_25_gram309_left := by decide +kernel

private def box19941_25_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram309_run0 0 0 1 11 (89510335018364) true).map Grid.toRows)
private def box19941_25_gram309_right : Option (Grid 12) := box19941_25_gram309_rightRows.map Grid.ofRows
private theorem box19941_25_gram309_right_eq : splitChild? row19941Orientation.signs box19941_25_gram309_run0 0 0 1 11 (89510335018364) true = box19941_25_gram309_right := by decide +kernel

private def box19941_25_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram309_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b460b4653264b19781b671b6a7637565326370a630612060b49184817375b164b1b671703184b06320612071baa1b460b4605254b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_25_gram310_run0 : Option (Grid 12) := box19941_25_gram310_run0Rows.map Grid.ofRows
private theorem box19941_25_gram310_run0_eq : (box19941_25_gram309_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b460b4653264b19781b671b6a7637565326370a630612060b49184817375b164b1b671703184b06320612071baa1b460b4605254b150b140b1b671b051b7316120)) = box19941_25_gram310_run0 := by decide +kernel

private def box19941_25_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram310_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b4))).map Grid.toRows)
private def box19941_25_gram310_run32 : Option (Grid 12) := box19941_25_gram310_run32Rows.map Grid.ofRows
private theorem box19941_25_gram310_run32_eq : (box19941_25_gram310_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b4)) = box19941_25_gram310_run32 := by decide +kernel

private def box19941_25_gram310_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram310_run32.bind (run row19941Orientation.signs 12 0x809480b3b06390626052653250b140b1b6a1927197617261))).map Grid.toRows)
private def box19941_25_gram310_run64 : Option (Grid 12) := box19941_25_gram310_run64Rows.map Grid.ofRows
private theorem box19941_25_gram310_run64_eq : (box19941_25_gram310_run32.bind (run row19941Orientation.signs 12 0x809480b3b06390626052653250b140b1b6a1927197617261)) = box19941_25_gram310_run64 := by decide +kernel

private theorem box19941_25_gram310_run : box19941_25_gram309_left.bind (run row19941Orientation.signs 76 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b460b4653264b19781b671b6a7637565326370a630612060b49184817375b164b1b671703184b06320612071baa1b460b4605254b150b140b1b671b051b7316120) = box19941_25_gram310_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b460b4653264b19781b671b6a7637565326370a630612060b49184817375b164b1b671703184b06320612071baa1b460b4605254b150b140b1b671b051b7316120 box19941_25_gram310_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b4 box19941_25_gram310_run32_eq (box19941_25_gram310_run64_eq))

def box19941_25_gram310 : Tree 12 := .close 76 0x809480b3b06390626052653250b140b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a4a964b654b054b0635062653264b1b6a163b061b0b63061b460b4b654653264b1b6716130637561b460b4653264b19781b671b6a7637565326370a630612060b49184817375b164b1b671703184b06320612071baa1b460b4605254b150b140b1b671b051b7316120
private theorem box19941_25_gram310_checked : box19941_25_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram309_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram310_run (by decide +kernel)

private def box19941_25_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram309_right.bind (run row19941Orientation.signs 32 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351b341534190417031a6306320612074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6536052a5b164b154b1a3b150b140b1b671b251b051b341b7316120))).map Grid.toRows)
private def box19941_25_gram311_run0 : Option (Grid 12) := box19941_25_gram311_run0Rows.map Grid.ofRows
private theorem box19941_25_gram311_run0_eq : (box19941_25_gram309_right.bind (run row19941Orientation.signs 32 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351b341534190417031a6306320612074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6536052a5b164b154b1a3b150b140b1b671b251b051b341b7316120)) = box19941_25_gram311_run0 := by decide +kernel

private def box19941_25_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram311_run0.bind (run row19941Orientation.signs 32 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351))).map Grid.toRows)
private def box19941_25_gram311_run32 : Option (Grid 12) := box19941_25_gram311_run32Rows.map Grid.ofRows
private theorem box19941_25_gram311_run32_eq : (box19941_25_gram311_run0.bind (run row19941Orientation.signs 32 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351)) = box19941_25_gram311_run32 := by decide +kernel

private def box19941_25_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram311_run32.bind (run row19941Orientation.signs 17 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b6549062))).map Grid.toRows)
private def box19941_25_gram311_run64 : Option (Grid 12) := box19941_25_gram311_run64Rows.map Grid.ofRows
private theorem box19941_25_gram311_run64_eq : (box19941_25_gram311_run32.bind (run row19941Orientation.signs 17 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b6549062)) = box19941_25_gram311_run64 := by decide +kernel

private theorem box19941_25_gram311_run : box19941_25_gram309_right.bind (run row19941Orientation.signs 81 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351b341534190417031a6306320612074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6536052a5b164b154b1a3b150b140b1b671b251b051b341b7316120) = box19941_25_gram311_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351b341534190417031a6306320612074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6536052a5b164b154b1a3b150b140b1b671b251b051b341b7316120 box19941_25_gram311_run0_eq (run_from_eq row19941Orientation.signs 32 17 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351 box19941_25_gram311_run32_eq (box19941_25_gram311_run64_eq))

def box19941_25_gram311 : Tree 12 := .close 81 0xb094b0848073b06390626052653292b184b063b08490b980b630b26560b4b65490626052653264b163b192b150b190414031b98021306120321043bab6a79076b26561b460b4b974917487b3b073807321536052653264b150b140b19781b6714351b341534190417031a6306320612074ba43ba71bab6a7a1b461b460b4918487b381b3b073a6536052a5b164b154b1a3b150b140b1b671b251b051b341b7316120
private theorem box19941_25_gram311_checked : box19941_25_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram309_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram311_run (by decide +kernel)

def box19941_25_gram309 : Tree 12 := .split 13 0xb6a78173a653a051a34184b075ba43ba71baa5b4a1b454b140b1 1 11 (89510335018364) box19941_25_gram310 box19941_25_gram311
private theorem box19941_25_gram309_checked : box19941_25_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram303_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram309_run box19941_25_gram309_left_eq box19941_25_gram309_right_eq box19941_25_gram310_checked box19941_25_gram311_checked

def box19941_25_gram303 : Tree 12 := .split 14 0x615360526532652063208073605250b170b3b073708187b381b3b731 4 11 (61157902896870) box19941_25_gram304 box19941_25_gram309
private theorem box19941_25_gram303_checked : box19941_25_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram302_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram303_run box19941_25_gram303_left_eq box19941_25_gram303_right_eq box19941_25_gram304_checked box19941_25_gram309_checked

private def box19941_25_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram302_right.bind (run row19941Orientation.signs 7 0x6520605250b1b073705175baa5b3))).map Grid.toRows)
private def box19941_25_gram312_run0 : Option (Grid 12) := box19941_25_gram312_run0Rows.map Grid.ofRows
private theorem box19941_25_gram312_run0_eq : (box19941_25_gram302_right.bind (run row19941Orientation.signs 7 0x6520605250b1b073705175baa5b3)) = box19941_25_gram312_run0 := by decide +kernel

private theorem box19941_25_gram312_run : box19941_25_gram302_right.bind (run row19941Orientation.signs 7 0x6520605250b1b073705175baa5b3) = box19941_25_gram312_run0 :=
  box19941_25_gram312_run0_eq

private def box19941_25_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram312_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram312_left : Option (Grid 12) := box19941_25_gram312_leftRows.map Grid.ofRows
private theorem box19941_25_gram312_left_eq : splitChild? row19941Orientation.signs box19941_25_gram312_run0 0 0 4 11 (61157902896870) false = box19941_25_gram312_left := by decide +kernel

private def box19941_25_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram312_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram312_right : Option (Grid 12) := box19941_25_gram312_rightRows.map Grid.ofRows
private theorem box19941_25_gram312_right_eq : splitChild? row19941Orientation.signs box19941_25_gram312_run0 0 0 4 11 (61157902896870) true = box19941_25_gram312_right := by decide +kernel

private def box19941_25_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram312_left.bind (run row19941Orientation.signs 32 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653b253536260526532603250b1b73021306320321021b5b0a3b2536052653250b1b251a341213063203210b07321534351a0517051534175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram313_run0 : Option (Grid 12) := box19941_25_gram313_run0Rows.map Grid.ofRows
private theorem box19941_25_gram313_run0_eq : (box19941_25_gram312_left.bind (run row19941Orientation.signs 32 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653b253536260526532603250b1b73021306320321021b5b0a3b2536052653250b1b251a341213063203210b07321534351a0517051534175ba43baa5b4a1b454b1)) = box19941_25_gram313_run0 := by decide +kernel

private def box19941_25_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram313_run0.bind (run row19941Orientation.signs 11 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653))).map Grid.toRows)
private def box19941_25_gram313_run32 : Option (Grid 12) := box19941_25_gram313_run32Rows.map Grid.ofRows
private theorem box19941_25_gram313_run32_eq : (box19941_25_gram313_run0.bind (run row19941Orientation.signs 11 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653)) = box19941_25_gram313_run32 := by decide +kernel

private theorem box19941_25_gram313_run : box19941_25_gram312_left.bind (run row19941Orientation.signs 43 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653b253536260526532603250b1b73021306320321021b5b0a3b2536052653250b1b251a341213063203210b07321534351a0517051534175ba43baa5b4a1b454b1) = box19941_25_gram313_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653b253536260526532603250b1b73021306320321021b5b0a3b2536052653250b1b251a341213063203210b07321534351a0517051534175ba43baa5b4a1b454b1 box19941_25_gram313_run0_eq (box19941_25_gram313_run32_eq)

def box19941_25_gram313 : Tree 12 := .close 43 0xa36263b0b63063203210b6a721b5a675a5b3a2b3a653b253536260526532603250b1b73021306320321021b5b0a3b2536052653250b1b251a341213063203210b07321534351a0517051534175ba43baa5b4a1b454b1
private theorem box19941_25_gram313_checked : box19941_25_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram312_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram313_run (by decide +kernel)

private def box19941_25_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4))).map Grid.toRows)
private def box19941_25_gram314_run0 : Option (Grid 12) := box19941_25_gram314_run0Rows.map Grid.ofRows
private theorem box19941_25_gram314_run0_eq : (box19941_25_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4)) = box19941_25_gram314_run0 := by decide +kernel

private theorem box19941_25_gram314_run : box19941_25_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4) = box19941_25_gram314_run0 :=
  box19941_25_gram314_run0_eq

private def box19941_25_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram314_run0 0 0 1 11 (89510335018364) false).map Grid.toRows)
private def box19941_25_gram314_left : Option (Grid 12) := box19941_25_gram314_leftRows.map Grid.ofRows
private theorem box19941_25_gram314_left_eq : splitChild? row19941Orientation.signs box19941_25_gram314_run0 0 0 1 11 (89510335018364) false = box19941_25_gram314_left := by decide +kernel

private def box19941_25_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram314_run0 0 0 1 11 (89510335018364) true).map Grid.toRows)
private def box19941_25_gram314_right : Option (Grid 12) := box19941_25_gram314_rightRows.map Grid.ofRows
private theorem box19941_25_gram314_right_eq : splitChild? row19941Orientation.signs box19941_25_gram314_run0 0 0 1 11 (89510335018364) true = box19941_25_gram314_right := by decide +kernel

private def box19941_25_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram314_left.bind (run row19941Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19941_25_gram315_run0 : Option (Grid 12) := box19941_25_gram315_run0Rows.map Grid.ofRows
private theorem box19941_25_gram315_run0_eq : (box19941_25_gram314_left.bind (run row19941Orientation.signs 3 0x10b3b051b031)) = box19941_25_gram315_run0 := by decide +kernel

private theorem box19941_25_gram315_run : box19941_25_gram314_left.bind (run row19941Orientation.signs 3 0x10b3b051b031) = box19941_25_gram315_run0 :=
  box19941_25_gram315_run0_eq

def box19941_25_gram315 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19941_25_gram315_checked : box19941_25_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram314_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram315_run (by decide +kernel)

private def box19941_25_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram314_right.bind (run row19941Orientation.signs 28 0xa36263b063203210b6a7a3b521b5a675a5b3a2b3a653b25353626532603275b1b7306320321075ba21b5a5b4b253605254b150b1b251b051))).map Grid.toRows)
private def box19941_25_gram316_run0 : Option (Grid 12) := box19941_25_gram316_run0Rows.map Grid.ofRows
private theorem box19941_25_gram316_run0_eq : (box19941_25_gram314_right.bind (run row19941Orientation.signs 28 0xa36263b063203210b6a7a3b521b5a675a5b3a2b3a653b25353626532603275b1b7306320321075ba21b5a5b4b253605254b150b1b251b051)) = box19941_25_gram316_run0 := by decide +kernel

private theorem box19941_25_gram316_run : box19941_25_gram314_right.bind (run row19941Orientation.signs 28 0xa36263b063203210b6a7a3b521b5a675a5b3a2b3a653b25353626532603275b1b7306320321075ba21b5a5b4b253605254b150b1b251b051) = box19941_25_gram316_run0 :=
  box19941_25_gram316_run0_eq

def box19941_25_gram316 : Tree 12 := .close 28 0xa36263b063203210b6a7a3b521b5a675a5b3a2b3a653b25353626532603275b1b7306320321075ba21b5a5b4b253605254b150b1b251b051
private theorem box19941_25_gram316_checked : box19941_25_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram316_run (by decide +kernel)

def box19941_25_gram314 : Tree 12 := .split 7 0x653263206052b073703171baa1b4 1 11 (89510335018364) box19941_25_gram315 box19941_25_gram316
private theorem box19941_25_gram314_checked : box19941_25_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram312_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram314_run box19941_25_gram314_left_eq box19941_25_gram314_right_eq box19941_25_gram315_checked box19941_25_gram316_checked

def box19941_25_gram312 : Tree 12 := .split 7 0x6520605250b1b073705175baa5b3 4 11 (61157902896870) box19941_25_gram313 box19941_25_gram314
private theorem box19941_25_gram312_checked : box19941_25_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram302_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram312_run box19941_25_gram312_left_eq box19941_25_gram312_right_eq box19941_25_gram313_checked box19941_25_gram314_checked

def box19941_25_gram302 : Tree 12 := .split 8 0xa3414351a251a5b4a1b454b1b051b731 3 11 (-106521794291262) box19941_25_gram303 box19941_25_gram312
theorem box19941_25_gram302_checked : box19941_25_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram288_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram302_run box19941_25_gram302_left_eq box19941_25_gram302_right_eq box19941_25_gram303_checked box19941_25_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
