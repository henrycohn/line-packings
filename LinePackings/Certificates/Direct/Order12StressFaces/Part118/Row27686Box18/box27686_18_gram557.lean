module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram527_right.bind (run row27686Orientation.signs 28 0xa4712173a03121306320321075a321732130321043a72173607273a1a3715371a93170319230321075a371a3a173217373a1a471a3712130))).map Grid.toRows)
private def box27686_18_gram557_run0 : Option (Grid 12) := box27686_18_gram557_run0Rows.map Grid.ofRows
private theorem box27686_18_gram557_run0_eq : (box27686_18_gram527_right.bind (run row27686Orientation.signs 28 0xa4712173a03121306320321075a321732130321043a72173607273a1a3715371a93170319230321075a371a3a173217373a1a471a3712130)) = box27686_18_gram557_run0 := by decide +kernel

private theorem box27686_18_gram557_run : box27686_18_gram527_right.bind (run row27686Orientation.signs 28 0xa4712173a03121306320321075a321732130321043a72173607273a1a3715371a93170319230321075a371a3a173217373a1a471a3712130) = box27686_18_gram557_run0 :=
  box27686_18_gram557_run0_eq

private def box27686_18_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram557_run0 0 0 3 7 (-2040733866394) false).map Grid.toRows)
private def box27686_18_gram557_left : Option (Grid 12) := box27686_18_gram557_leftRows.map Grid.ofRows
private theorem box27686_18_gram557_left_eq : splitChild? row27686Orientation.signs box27686_18_gram557_run0 0 0 3 7 (-2040733866394) false = box27686_18_gram557_left := by decide +kernel

private def box27686_18_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram557_run0 0 0 3 7 (-2040733866394) true).map Grid.toRows)
private def box27686_18_gram557_right : Option (Grid 12) := box27686_18_gram557_rightRows.map Grid.ofRows
private theorem box27686_18_gram557_right_eq : splitChild? row27686Orientation.signs box27686_18_gram557_run0 0 0 3 7 (-2040733866394) true = box27686_18_gram557_right := by decide +kernel

private def box27686_18_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram557_left.bind (run row27686Orientation.signs 32 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a653914376a263526052703273a1a4715471a371537143714231a031703150314031a9402130321075a352a371a350a3a273a1732173a073a37153714371703121303210))).map Grid.toRows)
private def box27686_18_gram558_run0 : Option (Grid 12) := box27686_18_gram558_run0Rows.map Grid.ofRows
private theorem box27686_18_gram558_run0_eq : (box27686_18_gram557_left.bind (run row27686Orientation.signs 32 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a653914376a263526052703273a1a4715471a371537143714231a031703150314031a9402130321075a352a371a350a3a273a1732173a073a37153714371703121303210)) = box27686_18_gram558_run0 := by decide +kernel

private def box27686_18_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram558_run0.bind (run row27686Orientation.signs 32 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a6539143))).map Grid.toRows)
private def box27686_18_gram558_run32 : Option (Grid 12) := box27686_18_gram558_run32Rows.map Grid.ofRows
private theorem box27686_18_gram558_run32_eq : (box27686_18_gram558_run0.bind (run row27686Orientation.signs 32 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a6539143)) = box27686_18_gram558_run32 := by decide +kernel

private def box27686_18_gram558_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram558_run32.bind (run row27686Orientation.signs 4 0x7641762164909610))).map Grid.toRows)
private def box27686_18_gram558_run64 : Option (Grid 12) := box27686_18_gram558_run64Rows.map Grid.ofRows
private theorem box27686_18_gram558_run64_eq : (box27686_18_gram558_run32.bind (run row27686Orientation.signs 4 0x7641762164909610)) = box27686_18_gram558_run64 := by decide +kernel

private theorem box27686_18_gram558_run : box27686_18_gram557_left.bind (run row27686Orientation.signs 68 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a653914376a263526052703273a1a4715471a371537143714231a031703150314031a9402130321075a352a371a350a3a273a1732173a073a37153714371703121303210) = box27686_18_gram558_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a653914376a263526052703273a1a4715471a371537143714231a031703150314031a9402130321075a352a371a350a3a273a1732173a073a37153714371703121303210 box27686_18_gram558_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a6539143 box27686_18_gram558_run32_eq (box27686_18_gram558_run64_eq))

def box27686_18_gram558 : Tree 12 := .close 68 0x764176216490961061a5647590a3a69321736492637260726352605250314031762192a06450a94021309610321042a764a561a575a352a390a3a2735273a1732173a073a653914376a263526052703273a1a4715471a371537143714231a031703150314031a9402130321075a352a371a350a3a273a1732173a073a37153714371703121303210
private theorem box27686_18_gram558_checked : box27686_18_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram558_run (by decide +kernel)

private def box27686_18_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram557_right.bind (run row27686Orientation.signs 19 0x61a52173a65363522130321052732173a03140312130321043a775a3a1732173765321303210))).map Grid.toRows)
private def box27686_18_gram559_run0 : Option (Grid 12) := box27686_18_gram559_run0Rows.map Grid.ofRows
private theorem box27686_18_gram559_run0_eq : (box27686_18_gram557_right.bind (run row27686Orientation.signs 19 0x61a52173a65363522130321052732173a03140312130321043a775a3a1732173765321303210)) = box27686_18_gram559_run0 := by decide +kernel

private theorem box27686_18_gram559_run : box27686_18_gram557_right.bind (run row27686Orientation.signs 19 0x61a52173a65363522130321052732173a03140312130321043a775a3a1732173765321303210) = box27686_18_gram559_run0 :=
  box27686_18_gram559_run0_eq

private def box27686_18_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram559_run0 0 0 1 7 (-55151642641062) false).map Grid.toRows)
private def box27686_18_gram559_left : Option (Grid 12) := box27686_18_gram559_leftRows.map Grid.ofRows
private theorem box27686_18_gram559_left_eq : splitChild? row27686Orientation.signs box27686_18_gram559_run0 0 0 1 7 (-55151642641062) false = box27686_18_gram559_left := by decide +kernel

private def box27686_18_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram559_run0 0 0 1 7 (-55151642641062) true).map Grid.toRows)
private def box27686_18_gram559_right : Option (Grid 12) := box27686_18_gram559_rightRows.map Grid.ofRows
private theorem box27686_18_gram559_right_eq : splitChild? row27686Orientation.signs box27686_18_gram559_run0 0 0 1 7 (-55151642641062) true = box27686_18_gram559_right := by decide +kernel

private def box27686_18_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram559_left.bind (run row27686Orientation.signs 32 0x9562a940961061a592a390a35273605254715031a94075a3827352739143a471537164515041a0314031a62143a787a375a3a273a173a0735471a37153714371703121303210))).map Grid.toRows)
private def box27686_18_gram560_run0 : Option (Grid 12) := box27686_18_gram560_run0Rows.map Grid.ofRows
private theorem box27686_18_gram560_run0_eq : (box27686_18_gram559_left.bind (run row27686Orientation.signs 32 0x9562a940961061a592a390a35273605254715031a94075a3827352739143a471537164515041a0314031a62143a787a375a3a273a173a0735471a37153714371703121303210)) = box27686_18_gram560_run0 := by decide +kernel

private def box27686_18_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram560_run0.bind (run row27686Orientation.signs 3 0x9562a9409610))).map Grid.toRows)
private def box27686_18_gram560_run32 : Option (Grid 12) := box27686_18_gram560_run32Rows.map Grid.ofRows
private theorem box27686_18_gram560_run32_eq : (box27686_18_gram560_run0.bind (run row27686Orientation.signs 3 0x9562a9409610)) = box27686_18_gram560_run32 := by decide +kernel

private theorem box27686_18_gram560_run : box27686_18_gram559_left.bind (run row27686Orientation.signs 35 0x9562a940961061a592a390a35273605254715031a94075a3827352739143a471537164515041a0314031a62143a787a375a3a273a173a0735471a37153714371703121303210) = box27686_18_gram560_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9562a940961061a592a390a35273605254715031a94075a3827352739143a471537164515041a0314031a62143a787a375a3a273a173a0735471a37153714371703121303210 box27686_18_gram560_run0_eq (box27686_18_gram560_run32_eq)

private def box27686_18_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram560_run32 0 0 1 10 (156817268733415) false).map Grid.toRows)
private def box27686_18_gram560_left : Option (Grid 12) := box27686_18_gram560_leftRows.map Grid.ofRows
private theorem box27686_18_gram560_left_eq : splitChild? row27686Orientation.signs box27686_18_gram560_run32 0 0 1 10 (156817268733415) false = box27686_18_gram560_left := by decide +kernel

private def box27686_18_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram560_run32 0 0 1 10 (156817268733415) true).map Grid.toRows)
private def box27686_18_gram560_right : Option (Grid 12) := box27686_18_gram560_rightRows.map Grid.ofRows
private theorem box27686_18_gram560_right_eq : splitChild? row27686Orientation.signs box27686_18_gram560_run32 0 0 1 10 (156817268733415) true = box27686_18_gram560_right := by decide +kernel

private def box27686_18_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram560_left.bind (run row27686Orientation.signs 32 0x64316321649063b960a996b8b39898b664929652954086b998b692a390a3965292a0a9409840954092a390a39562847142314031a621862192a0a940961084a743a761a580a350a3807387a182a1a471a031a621))).map Grid.toRows)
private def box27686_18_gram561_run0 : Option (Grid 12) := box27686_18_gram561_run0Rows.map Grid.ofRows
private theorem box27686_18_gram561_run0_eq : (box27686_18_gram560_left.bind (run row27686Orientation.signs 32 0x64316321649063b960a996b8b39898b664929652954086b998b692a390a3965292a0a9409840954092a390a39562847142314031a621862192a0a940961084a743a761a580a350a3807387a182a1a471a031a621)) = box27686_18_gram561_run0 := by decide +kernel

private def box27686_18_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram561_run0.bind (run row27686Orientation.signs 10 0x64316321649063b960a996b8b39898b664929652))).map Grid.toRows)
private def box27686_18_gram561_run32 : Option (Grid 12) := box27686_18_gram561_run32Rows.map Grid.ofRows
private theorem box27686_18_gram561_run32_eq : (box27686_18_gram561_run0.bind (run row27686Orientation.signs 10 0x64316321649063b960a996b8b39898b664929652)) = box27686_18_gram561_run32 := by decide +kernel

private theorem box27686_18_gram561_run : box27686_18_gram560_left.bind (run row27686Orientation.signs 42 0x64316321649063b960a996b8b39898b664929652954086b998b692a390a3965292a0a9409840954092a390a39562847142314031a621862192a0a940961084a743a761a580a350a3807387a182a1a471a031a621) = box27686_18_gram561_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x64316321649063b960a996b8b39898b664929652954086b998b692a390a3965292a0a9409840954092a390a39562847142314031a621862192a0a940961084a743a761a580a350a3807387a182a1a471a031a621 box27686_18_gram561_run0_eq (box27686_18_gram561_run32_eq)

def box27686_18_gram561 : Tree 12 := .close 42 0x64316321649063b960a996b8b39898b664929652954086b998b692a390a3965292a0a9409840954092a390a39562847142314031a621862192a0a940961084a743a761a580a350a3807387a182a1a471a031a621
private theorem box27686_18_gram561_checked : box27686_18_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram561_run (by decide +kernel)

private def box27686_18_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram560_right.bind (run row27686Orientation.signs 32 0x605460a350a3a69364935493a073a653645364929562965263525471a371537143714231a0317031403192a032a06450a940954063b943a7b375b79497a375a352a371a390a350a3b783a2735273a173a07387a173a1a471a371a431a031))).map Grid.toRows)
private def box27686_18_gram562_run0 : Option (Grid 12) := box27686_18_gram562_run0Rows.map Grid.ofRows
private theorem box27686_18_gram562_run0_eq : (box27686_18_gram560_right.bind (run row27686Orientation.signs 32 0x605460a350a3a69364935493a073a653645364929562965263525471a371537143714231a0317031403192a032a06450a940954063b943a7b375b79497a375a352a371a390a350a3b783a2735273a173a07387a173a1a471a371a431a031)) = box27686_18_gram562_run0 := by decide +kernel

private def box27686_18_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram562_run0.bind (run row27686Orientation.signs 15 0x605460a350a3a69364935493a073a653645364929562965263525471a371))).map Grid.toRows)
private def box27686_18_gram562_run32 : Option (Grid 12) := box27686_18_gram562_run32Rows.map Grid.ofRows
private theorem box27686_18_gram562_run32_eq : (box27686_18_gram562_run0.bind (run row27686Orientation.signs 15 0x605460a350a3a69364935493a073a653645364929562965263525471a371)) = box27686_18_gram562_run32 := by decide +kernel

private theorem box27686_18_gram562_run : box27686_18_gram560_right.bind (run row27686Orientation.signs 47 0x605460a350a3a69364935493a073a653645364929562965263525471a371537143714231a0317031403192a032a06450a940954063b943a7b375b79497a375a352a371a390a350a3b783a2735273a173a07387a173a1a471a371a431a031) = box27686_18_gram562_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x605460a350a3a69364935493a073a653645364929562965263525471a371537143714231a0317031403192a032a06450a940954063b943a7b375b79497a375a352a371a390a350a3b783a2735273a173a07387a173a1a471a371a431a031 box27686_18_gram562_run0_eq (box27686_18_gram562_run32_eq)

def box27686_18_gram562 : Tree 12 := .close 47 0x605460a350a3a69364935493a073a653645364929562965263525471a371537143714231a0317031403192a032a06450a940954063b943a7b375b79497a375a352a371a390a350a3b783a2735273a173a07387a173a1a471a371a431a031
private theorem box27686_18_gram562_checked : box27686_18_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram562_run (by decide +kernel)

def box27686_18_gram560 : Tree 12 := .split 35 0x9562a940961061a592a390a35273605254715031a94075a3827352739143a471537164515041a0314031a62143a787a375a3a273a173a0735471a37153714371703121303210 1 10 (156817268733415) box27686_18_gram561 box27686_18_gram562
private theorem box27686_18_gram560_checked : box27686_18_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram559_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram560_run box27686_18_gram560_left_eq box27686_18_gram560_right_eq box27686_18_gram561_checked box27686_18_gram562_checked

private def box27686_18_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram559_right.bind (run row27686Orientation.signs 32 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a164a173a19671a471a37153714371a6217621a9402130321081a76375617587a375a371a3a1732173a07391437632643287a1a371537143717031762121303210))).map Grid.toRows)
private def box27686_18_gram563_run0 : Option (Grid 12) := box27686_18_gram563_run0Rows.map Grid.ofRows
private theorem box27686_18_gram563_run0_eq : (box27686_18_gram559_right.bind (run row27686Orientation.signs 32 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a164a173a19671a471a37153714371a6217621a9402130321081a76375617587a375a371a3a1732173a07391437632643287a1a371537143717031762121303210)) = box27686_18_gram563_run0 := by decide +kernel

private def box27686_18_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram563_run0.bind (run row27686Orientation.signs 21 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a1))).map Grid.toRows)
private def box27686_18_gram563_run32 : Option (Grid 12) := box27686_18_gram563_run32Rows.map Grid.ofRows
private theorem box27686_18_gram563_run32_eq : (box27686_18_gram563_run0.bind (run row27686Orientation.signs 21 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a1)) = box27686_18_gram563_run32 := by decide +kernel

private theorem box27686_18_gram563_run : box27686_18_gram559_right.bind (run row27686Orientation.signs 53 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a164a173a19671a471a37153714371a6217621a9402130321081a76375617587a375a371a3a1732173a07391437632643287a1a371537143717031762121303210) = box27686_18_gram563_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a164a173a19671a471a37153714371a6217621a9402130321081a76375617587a375a371a3a1732173a07391437632643287a1a371537143717031762121303210 box27686_18_gram563_run0_eq (box27686_18_gram563_run32_eq)

def box27686_18_gram563 : Tree 12 := .close 53 0x765475a364937653645376325471a371321063b943a7b3756375b79497a396a375a3b7832173637287a164a173a19671a471a37153714371a6217621a9402130321081a76375617587a375a371a3a1732173a07391437632643287a1a371537143717031762121303210
private theorem box27686_18_gram563_checked : box27686_18_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram559_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram563_run (by decide +kernel)

def box27686_18_gram559 : Tree 12 := .split 19 0x61a52173a65363522130321052732173a03140312130321043a775a3a1732173765321303210 1 7 (-55151642641062) box27686_18_gram560 box27686_18_gram563
private theorem box27686_18_gram559_checked : box27686_18_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram557_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram559_run box27686_18_gram559_left_eq box27686_18_gram559_right_eq box27686_18_gram560_checked box27686_18_gram563_checked

def box27686_18_gram557 : Tree 12 := .split 28 0xa4712173a03121306320321075a321732130321043a72173607273a1a3715371a93170319230321075a371a3a173217373a1a471a3712130 3 7 (-2040733866394) box27686_18_gram558 box27686_18_gram559
theorem box27686_18_gram557_checked : box27686_18_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram527_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram557_run box27686_18_gram557_left_eq box27686_18_gram557_right_eq box27686_18_gram558_checked box27686_18_gram559_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
