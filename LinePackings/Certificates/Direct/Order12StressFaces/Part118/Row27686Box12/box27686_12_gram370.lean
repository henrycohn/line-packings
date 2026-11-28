module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram369_left.bind (run row27686Orientation.signs 3 0x75a1a9419230))).map Grid.toRows)
private def box27686_12_gram370_run0 : Option (Grid 12) := box27686_12_gram370_run0Rows.map Grid.ofRows
private theorem box27686_12_gram370_run0_eq : (box27686_12_gram369_left.bind (run row27686Orientation.signs 3 0x75a1a9419230)) = box27686_12_gram370_run0 := by decide +kernel

private theorem box27686_12_gram370_run : box27686_12_gram369_left.bind (run row27686Orientation.signs 3 0x75a1a9419230) = box27686_12_gram370_run0 :=
  box27686_12_gram370_run0_eq

private def box27686_12_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram370_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram370_left : Option (Grid 12) := box27686_12_gram370_leftRows.map Grid.ofRows
private theorem box27686_12_gram370_left_eq : splitChild? row27686Orientation.signs box27686_12_gram370_run0 0 0 3 7 (2293395587369) false = box27686_12_gram370_left := by decide +kernel

private def box27686_12_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram370_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram370_right : Option (Grid 12) := box27686_12_gram370_rightRows.map Grid.ofRows
private theorem box27686_12_gram370_right_eq : splitChild? row27686Orientation.signs box27686_12_gram370_run0 0 0 3 7 (2293395587369) true = box27686_12_gram370_right := by decide +kernel

private def box27686_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram370_left.bind (run row27686Orientation.signs 5 0x21732130321021732130))).map Grid.toRows)
private def box27686_12_gram371_run0 : Option (Grid 12) := box27686_12_gram371_run0Rows.map Grid.ofRows
private theorem box27686_12_gram371_run0_eq : (box27686_12_gram370_left.bind (run row27686Orientation.signs 5 0x21732130321021732130)) = box27686_12_gram371_run0 := by decide +kernel

private theorem box27686_12_gram371_run : box27686_12_gram370_left.bind (run row27686Orientation.signs 5 0x21732130321021732130) = box27686_12_gram371_run0 :=
  box27686_12_gram371_run0_eq

private def box27686_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram371_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram371_left : Option (Grid 12) := box27686_12_gram371_leftRows.map Grid.ofRows
private theorem box27686_12_gram371_left_eq : splitChild? row27686Orientation.signs box27686_12_gram371_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram371_left := by decide +kernel

private def box27686_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram371_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram371_right : Option (Grid 12) := box27686_12_gram371_rightRows.map Grid.ofRows
private theorem box27686_12_gram371_right_eq : splitChild? row27686Orientation.signs box27686_12_gram371_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram371_right := by decide +kernel

private def box27686_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram371_left.bind (run row27686Orientation.signs 32 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a94098409140321084938471537198406320847321738073605250314031321087a375a3849352732173a073507398539543914375a1a4715471a371637153714371703121303210))).map Grid.toRows)
private def box27686_12_gram372_run0 : Option (Grid 12) := box27686_12_gram372_run0Rows.map Grid.ofRows
private theorem box27686_12_gram372_run0_eq : (box27686_12_gram371_left.bind (run row27686Orientation.signs 32 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a94098409140321084938471537198406320847321738073605250314031321087a375a3849352732173a073507398539543914375a1a4715471a371637153714371703121303210)) = box27686_12_gram372_run0 := by decide +kernel

private def box27686_12_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram372_run0.bind (run row27686Orientation.signs 22 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a940984091403210))).map Grid.toRows)
private def box27686_12_gram372_run32 : Option (Grid 12) := box27686_12_gram372_run32Rows.map Grid.ofRows
private theorem box27686_12_gram372_run32_eq : (box27686_12_gram372_run0.bind (run row27686Orientation.signs 22 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a940984091403210)) = box27686_12_gram372_run32 := by decide +kernel

private theorem box27686_12_gram372_run : box27686_12_gram371_left.bind (run row27686Orientation.signs 54 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a94098409140321084938471537198406320847321738073605250314031321087a375a3849352732173a073507398539543914375a1a4715471a371637153714371703121303210) = box27686_12_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a94098409140321084938471537198406320847321738073605250314031321087a375a3849352732173a073507398539543914375a1a4715471a371637153714371703121303210 box27686_12_gram372_run0_eq (box27686_12_gram372_run32_eq)

private def box27686_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram372_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram372_left : Option (Grid 12) := box27686_12_gram372_leftRows.map Grid.ofRows
private theorem box27686_12_gram372_left_eq : splitChild? row27686Orientation.signs box27686_12_gram372_run32 0 0 1 10 (124759481587751) false = box27686_12_gram372_left := by decide +kernel

private def box27686_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram372_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram372_right : Option (Grid 12) := box27686_12_gram372_rightRows.map Grid.ofRows
private theorem box27686_12_gram372_right_eq : splitChild? row27686Orientation.signs box27686_12_gram372_run32 0 0 1 10 (124759481587751) true = box27686_12_gram372_right := by decide +kernel

private def box27686_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram372_left.bind (run row27686Orientation.signs 32 0x9265957496a392a3a6939783a6539562635296a154a1a490a94063b996b8b398a675a094917498a387a392a390a3a98397839873a273527387a175a1a471a37186213210))).map Grid.toRows)
private def box27686_12_gram373_run0 : Option (Grid 12) := box27686_12_gram373_run0Rows.map Grid.ofRows
private theorem box27686_12_gram373_run0_eq : (box27686_12_gram372_left.bind (run row27686Orientation.signs 32 0x9265957496a392a3a6939783a6539562635296a154a1a490a94063b996b8b398a675a094917498a387a392a390a3a98397839873a273527387a175a1a471a37186213210)) = box27686_12_gram373_run0 := by decide +kernel

private def box27686_12_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram373_run0.bind (run row27686Orientation.signs 2 0x92659574))).map Grid.toRows)
private def box27686_12_gram373_run32 : Option (Grid 12) := box27686_12_gram373_run32Rows.map Grid.ofRows
private theorem box27686_12_gram373_run32_eq : (box27686_12_gram373_run0.bind (run row27686Orientation.signs 2 0x92659574)) = box27686_12_gram373_run32 := by decide +kernel

private theorem box27686_12_gram373_run : box27686_12_gram372_left.bind (run row27686Orientation.signs 34 0x9265957496a392a3a6939783a6539562635296a154a1a490a94063b996b8b398a675a094917498a387a392a390a3a98397839873a273527387a175a1a471a37186213210) = box27686_12_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9265957496a392a3a6939783a6539562635296a154a1a490a94063b996b8b398a675a094917498a387a392a390a3a98397839873a273527387a175a1a471a37186213210 box27686_12_gram373_run0_eq (box27686_12_gram373_run32_eq)

def box27686_12_gram373 : Tree 12 := .close 34 0x9265957496a392a3a6939783a6539562635296a154a1a490a94063b996b8b398a675a094917498a387a392a390a3a98397839873a273527387a175a1a471a37186213210
private theorem box27686_12_gram373_checked : box27686_12_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram373_run (by decide +kernel)

private def box27686_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram372_right.bind (run row27686Orientation.signs 32 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a2735273605254715371a0519741a341a041a6218621a9409140321061a5a675917497a387a390a3a983a2738273527321735073a653635275a1a471a371a0413210))).map Grid.toRows)
private def box27686_12_gram374_run0 : Option (Grid 12) := box27686_12_gram374_run0Rows.map Grid.ofRows
private theorem box27686_12_gram374_run0_eq : (box27686_12_gram372_right.bind (run row27686Orientation.signs 32 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a2735273605254715371a0519741a341a041a6218621a9409140321061a5a675917497a387a390a3a983a2738273527321735073a653635275a1a471a371a0413210)) = box27686_12_gram374_run0 := by decide +kernel

private def box27686_12_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram374_run0.bind (run row27686Orientation.signs 17 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a273))).map Grid.toRows)
private def box27686_12_gram374_run32 : Option (Grid 12) := box27686_12_gram374_run32Rows.map Grid.ofRows
private theorem box27686_12_gram374_run32_eq : (box27686_12_gram374_run0.bind (run row27686Orientation.signs 17 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a273)) = box27686_12_gram374_run32 := by decide +kernel

private theorem box27686_12_gram374_run : box27686_12_gram372_right.bind (run row27686Orientation.signs 49 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a2735273605254715371a0519741a341a041a6218621a9409140321061a5a675917497a387a390a3a983a2738273527321735073a653635275a1a471a371a0413210) = box27686_12_gram374_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a2735273605254715371a0519741a341a041a6218621a9409140321061a5a675917497a387a390a3a983a2738273527321735073a653635275a1a471a371a0413210 box27686_12_gram374_run0_eq (box27686_12_gram374_run32_eq)

def box27686_12_gram374 : Tree 12 := .close 49 0xa965a6939562635296a1a690a94096b861a59574917492a390a3a98397839873a2735273605254715371a0519741a341a041a6218621a9409140321061a5a675917497a387a390a3a983a2738273527321735073a653635275a1a471a371a0413210
private theorem box27686_12_gram374_checked : box27686_12_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram374_run (by decide +kernel)

def box27686_12_gram372 : Tree 12 := .split 54 0x61a5827352732173a6536352321052738173217387413210849381732173974187415031a94098409140321084938471537198406320847321738073605250314031321087a375a3849352732173a073507398539543914375a1a4715471a371637153714371703121303210 1 10 (124759481587751) box27686_12_gram373 box27686_12_gram374
private theorem box27686_12_gram372_checked : box27686_12_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram372_run box27686_12_gram372_left_eq box27686_12_gram372_right_eq box27686_12_gram373_checked box27686_12_gram374_checked

private def box27686_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram371_right.bind (run row27686Orientation.signs 32 0x61a52173a6212130321061a5a27376a25031a62161529140213032108573a273527321738571537197314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_12_gram375_run0 : Option (Grid 12) := box27686_12_gram375_run0Rows.map Grid.ofRows
private theorem box27686_12_gram375_run0_eq : (box27686_12_gram371_right.bind (run row27686Orientation.signs 32 0x61a52173a6212130321061a5a27376a25031a62161529140213032108573a273527321738571537197314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210)) = box27686_12_gram375_run0 := by decide +kernel

private def box27686_12_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram375_run0.bind (run row27686Orientation.signs 8 0x61a52173a6212130321061a5a27376a2))).map Grid.toRows)
private def box27686_12_gram375_run32 : Option (Grid 12) := box27686_12_gram375_run32Rows.map Grid.ofRows
private theorem box27686_12_gram375_run32_eq : (box27686_12_gram375_run0.bind (run row27686Orientation.signs 8 0x61a52173a6212130321061a5a27376a2)) = box27686_12_gram375_run32 := by decide +kernel

private theorem box27686_12_gram375_run : box27686_12_gram371_right.bind (run row27686Orientation.signs 40 0x61a52173a6212130321061a5a27376a25031a62161529140213032108573a273527321738571537197314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210) = box27686_12_gram375_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a52173a6212130321061a5a27376a25031a62161529140213032108573a273527321738571537197314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210 box27686_12_gram375_run0_eq (box27686_12_gram375_run32_eq)

private def box27686_12_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram375_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram375_left : Option (Grid 12) := box27686_12_gram375_leftRows.map Grid.ofRows
private theorem box27686_12_gram375_left_eq : splitChild? row27686Orientation.signs box27686_12_gram375_run32 0 0 1 10 (124759481587751) false = box27686_12_gram375_left := by decide +kernel

private def box27686_12_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram375_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram375_right : Option (Grid 12) := box27686_12_gram375_rightRows.map Grid.ofRows
private theorem box27686_12_gram375_right_eq : splitChild? row27686Orientation.signs box27686_12_gram375_run32 0 0 1 10 (124759481587751) true = box27686_12_gram375_right := by decide +kernel

private def box27686_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram375_left.bind (run row27686Orientation.signs 27 0xa19491a3a98398739781984098b686a584a587a385a380a38493857380739853954387a175a154a19671a471a371a621762121303210))).map Grid.toRows)
private def box27686_12_gram376_run0 : Option (Grid 12) := box27686_12_gram376_run0Rows.map Grid.ofRows
private theorem box27686_12_gram376_run0_eq : (box27686_12_gram375_left.bind (run row27686Orientation.signs 27 0xa19491a3a98398739781984098b686a584a587a385a380a38493857380739853954387a175a154a19671a471a371a621762121303210)) = box27686_12_gram376_run0 := by decide +kernel

private theorem box27686_12_gram376_run : box27686_12_gram375_left.bind (run row27686Orientation.signs 27 0xa19491a3a98398739781984098b686a584a587a385a380a38493857380739853954387a175a154a19671a471a371a621762121303210) = box27686_12_gram376_run0 :=
  box27686_12_gram376_run0_eq

def box27686_12_gram376 : Tree 12 := .close 27 0xa19491a3a98398739781984098b686a584a587a385a380a38493857380739853954387a175a154a19671a471a371a621762121303210
private theorem box27686_12_gram376_checked : box27686_12_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram376_run (by decide +kernel)

private def box27686_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram375_right.bind (run row27686Orientation.signs 32 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741a621a94098409140321084a761a597a387a375a390a380a38493a983527321738073507398539543763287a175a154a1a471a3716371a041a621762121303210))).map Grid.toRows)
private def box27686_12_gram377_run0 : Option (Grid 12) := box27686_12_gram377_run0Rows.map Grid.ofRows
private theorem box27686_12_gram377_run0_eq : (box27686_12_gram375_right.bind (run row27686Orientation.signs 32 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741a621a94098409140321084a761a597a387a375a390a380a38493a983527321738073507398539543763287a175a154a1a471a3716371a041a621762121303210)) = box27686_12_gram377_run0 := by decide +kernel

private def box27686_12_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram377_run0.bind (run row27686Orientation.signs 21 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741))).map Grid.toRows)
private def box27686_12_gram377_run32 : Option (Grid 12) := box27686_12_gram377_run32Rows.map Grid.ofRows
private theorem box27686_12_gram377_run32_eq : (box27686_12_gram377_run0.bind (run row27686Orientation.signs 21 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741)) = box27686_12_gram377_run32 := by decide +kernel

private theorem box27686_12_gram377_run : box27686_12_gram375_right.bind (run row27686Orientation.signs 53 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741a621a94098409140321084a761a597a387a375a390a380a38493a983527321738073507398539543763287a175a154a1a471a3716371a041a621762121303210) = box27686_12_gram377_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741a621a94098409140321084a761a597a387a375a390a380a38493a983527321738073507398539543763287a175a154a1a471a3716371a041a621762121303210 box27686_12_gram377_run0_eq (box27686_12_gram377_run32_eq)

def box27686_12_gram377 : Tree 12 := .close 53 0x961061a960a996b8a09898b686a561a590a3a693a9838573807363526052967163715371a05170519741a621a94098409140321084a761a597a387a375a390a380a38493a983527321738073507398539543763287a175a154a1a471a3716371a041a621762121303210
private theorem box27686_12_gram377_checked : box27686_12_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram377_run (by decide +kernel)

def box27686_12_gram375 : Tree 12 := .split 40 0x61a52173a6212130321061a5a27376a25031a62161529140213032108573a273527321738571537197314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210 1 10 (124759481587751) box27686_12_gram376 box27686_12_gram377
private theorem box27686_12_gram375_checked : box27686_12_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram375_run box27686_12_gram375_left_eq box27686_12_gram375_right_eq box27686_12_gram376_checked box27686_12_gram377_checked

def box27686_12_gram371 : Tree 12 := .split 5 0x21732130321021732130 1 7 (-78228204475853) box27686_12_gram372 box27686_12_gram375
private theorem box27686_12_gram371_checked : box27686_12_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram371_run box27686_12_gram371_left_eq box27686_12_gram371_right_eq box27686_12_gram372_checked box27686_12_gram375_checked

private def box27686_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram370_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173321021732130321021732130))).map Grid.toRows)
private def box27686_12_gram378_run0 : Option (Grid 12) := box27686_12_gram378_run0Rows.map Grid.ofRows
private theorem box27686_12_gram378_run0_eq : (box27686_12_gram370_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173321021732130321021732130)) = box27686_12_gram378_run0 := by decide +kernel

private theorem box27686_12_gram378_run : box27686_12_gram370_right.bind (run row27686Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173321021732130321021732130) = box27686_12_gram378_run0 :=
  box27686_12_gram378_run0_eq

private def box27686_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram378_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram378_left : Option (Grid 12) := box27686_12_gram378_leftRows.map Grid.ofRows
private theorem box27686_12_gram378_left_eq : splitChild? row27686Orientation.signs box27686_12_gram378_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram378_left := by decide +kernel

private def box27686_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram378_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram378_right : Option (Grid 12) := box27686_12_gram378_rightRows.map Grid.ofRows
private theorem box27686_12_gram378_right_eq : splitChild? row27686Orientation.signs box27686_12_gram378_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram378_right := by decide +kernel

private def box27686_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram378_left.bind (run row27686Orientation.signs 18 0x817397418741a940849384719140981084738073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram379_run0 : Option (Grid 12) := box27686_12_gram379_run0Rows.map Grid.ofRows
private theorem box27686_12_gram379_run0_eq : (box27686_12_gram378_left.bind (run row27686Orientation.signs 18 0x817397418741a940849384719140981084738073403187a3a0739143a471a37143717031)) = box27686_12_gram379_run0 := by decide +kernel

private theorem box27686_12_gram379_run : box27686_12_gram378_left.bind (run row27686Orientation.signs 18 0x817397418741a940849384719140981084738073403187a3a0739143a471a37143717031) = box27686_12_gram379_run0 :=
  box27686_12_gram379_run0_eq

private def box27686_12_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram379_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram379_left : Option (Grid 12) := box27686_12_gram379_leftRows.map Grid.ofRows
private theorem box27686_12_gram379_left_eq : splitChild? row27686Orientation.signs box27686_12_gram379_run0 0 0 1 10 (124759481587751) false = box27686_12_gram379_left := by decide +kernel

private def box27686_12_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram379_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram379_right : Option (Grid 12) := box27686_12_gram379_rightRows.map Grid.ofRows
private theorem box27686_12_gram379_right_eq : splitChild? row27686Orientation.signs box27686_12_gram379_run0 0 0 1 10 (124759481587751) true = box27686_12_gram379_right := by decide +kernel

private def box27686_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram379_left.bind (run row27686Orientation.signs 13 0x917497839873917397a187a19174a9839783817387a1a3718741))).map Grid.toRows)
private def box27686_12_gram380_run0 : Option (Grid 12) := box27686_12_gram380_run0Rows.map Grid.ofRows
private theorem box27686_12_gram380_run0_eq : (box27686_12_gram379_left.bind (run row27686Orientation.signs 13 0x917497839873917397a187a19174a9839783817387a1a3718741)) = box27686_12_gram380_run0 := by decide +kernel

private theorem box27686_12_gram380_run : box27686_12_gram379_left.bind (run row27686Orientation.signs 13 0x917497839873917397a187a19174a9839783817387a1a3718741) = box27686_12_gram380_run0 :=
  box27686_12_gram380_run0_eq

def box27686_12_gram380 : Tree 12 := .close 13 0x917497839873917397a187a19174a9839783817387a1a3718741
private theorem box27686_12_gram380_checked : box27686_12_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram380_run (by decide +kernel)

private def box27686_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram379_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b398b79498a3a983b7839873a273527353718741a341a940974087a390a3a983a07375a1a471a371))).map Grid.toRows)
private def box27686_12_gram381_run0 : Option (Grid 12) := box27686_12_gram381_run0Rows.map Grid.ofRows
private theorem box27686_12_gram381_run0_eq : (box27686_12_gram379_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b398b79498a3a983b7839873a273527353718741a341a940974087a390a3a983a07375a1a471a371)) = box27686_12_gram381_run0 := by decide +kernel

private theorem box27686_12_gram381_run : box27686_12_gram379_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b398b79498a3a983b7839873a273527353718741a341a940974087a390a3a983a07375a1a471a371) = box27686_12_gram381_run0 :=
  box27686_12_gram381_run0_eq

def box27686_12_gram381 : Tree 12 := .close 23 0x52b6b2a3b573b398b79498a3a983b7839873a273527353718741a341a940974087a390a3a983a07375a1a471a371
private theorem box27686_12_gram381_checked : box27686_12_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram381_run (by decide +kernel)

def box27686_12_gram379 : Tree 12 := .split 18 0x817397418741a940849384719140981084738073403187a3a0739143a471a37143717031 1 10 (124759481587751) box27686_12_gram380 box27686_12_gram381
private theorem box27686_12_gram379_checked : box27686_12_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram379_run box27686_12_gram379_left_eq box27686_12_gram379_right_eq box27686_12_gram380_checked box27686_12_gram381_checked

private def box27686_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram378_right.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940984021306320321075a384938473527321738073809198715371973140312130321087a375a32173a0739143607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_12_gram382_run0 : Option (Grid 12) := box27686_12_gram382_run0Rows.map Grid.ofRows
private theorem box27686_12_gram382_run0_eq : (box27686_12_gram378_right.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940984021306320321075a384938473527321738073809198715371973140312130321087a375a32173a0739143607287a175a1a471a37153714371703121303210)) = box27686_12_gram382_run0 := by decide +kernel

private def box27686_12_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram382_run0.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940))).map Grid.toRows)
private def box27686_12_gram382_run32 : Option (Grid 12) := box27686_12_gram382_run32Rows.map Grid.ofRows
private theorem box27686_12_gram382_run32_eq : (box27686_12_gram382_run0.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940)) = box27686_12_gram382_run32 := by decide +kernel

private def box27686_12_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram382_run32.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041))).map Grid.toRows)
private def box27686_12_gram382_run64 : Option (Grid 12) := box27686_12_gram382_run64Rows.map Grid.ofRows
private theorem box27686_12_gram382_run64_eq : (box27686_12_gram382_run32.bind (run row27686Orientation.signs 32 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041)) = box27686_12_gram382_run64 := by decide +kernel

private def box27686_12_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram382_run64.bind (run row27686Orientation.signs 21 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b9))).map Grid.toRows)
private def box27686_12_gram382_run96 : Option (Grid 12) := box27686_12_gram382_run96Rows.map Grid.ofRows
private theorem box27686_12_gram382_run96_eq : (box27686_12_gram382_run64.bind (run row27686Orientation.signs 21 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b9)) = box27686_12_gram382_run96 := by decide +kernel

private theorem box27686_12_gram382_run : box27686_12_gram378_right.bind (run row27686Orientation.signs 117 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940984021306320321075a384938473527321738073809198715371973140312130321087a375a32173a0739143607287a175a1a471a37153714371703121303210) = box27686_12_gram382_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940984021306320321075a384938473527321738073809198715371973140312130321087a375a32173a0739143607287a175a1a471a37153714371703121303210 box27686_12_gram382_run0_eq (run_from_eq row27686Orientation.signs 32 53 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940 box27686_12_gram382_run32_eq (run_from_eq row27686Orientation.signs 32 21 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041 box27686_12_gram382_run64_eq (box27686_12_gram382_run96_eq)))

def box27686_12_gram382 : Tree 12 := .close 117 0x96819861862186b996b898b696a561a5a693a983a382956296716371826186216321a9409840321086b996b861a592a3a273827352738173217376a276329671847197418741a6218621632198409140321061a590a3a273827381732173954376a27632847187418041a621a9402130321061a590a38493a9839783a27381732173635254718741a621a94098402130321061a590a38493a983a27352732173a653635284715371a940984021306320321075a384938473527321738073809198715371973140312130321087a375a32173a0739143607287a175a1a471a37153714371703121303210
private theorem box27686_12_gram382_checked : box27686_12_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram382_run (by decide +kernel)

def box27686_12_gram378 : Tree 12 := .split 19 0x2173213032102173213032102173213032102173213032102173321021732130321021732130 1 7 (-78228204475853) box27686_12_gram379 box27686_12_gram382
private theorem box27686_12_gram378_checked : box27686_12_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram378_run box27686_12_gram378_left_eq box27686_12_gram378_right_eq box27686_12_gram379_checked box27686_12_gram382_checked

def box27686_12_gram370 : Tree 12 := .split 3 0x75a1a9419230 3 7 (2293395587369) box27686_12_gram371 box27686_12_gram378
theorem box27686_12_gram370_checked : box27686_12_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram370_run box27686_12_gram370_left_eq box27686_12_gram370_right_eq box27686_12_gram371_checked box27686_12_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
