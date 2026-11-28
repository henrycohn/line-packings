module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram18_left.bind (run row27516Orientation.signs 16 0x6394609484938193706276914391403165b97194609491848493439196419041))).map Grid.toRows)
private def box27516_13_gram19_run0 : Option (Grid 12) := box27516_13_gram19_run0Rows.map Grid.ofRows
private theorem box27516_13_gram19_run0_eq : (box27516_13_gram18_left.bind (run row27516Orientation.signs 16 0x6394609484938193706276914391403165b97194609491848493439196419041)) = box27516_13_gram19_run0 := by decide +kernel

private theorem box27516_13_gram19_run : box27516_13_gram18_left.bind (run row27516Orientation.signs 16 0x6394609484938193706276914391403165b97194609491848493439196419041) = box27516_13_gram19_run0 :=
  box27516_13_gram19_run0_eq

private def box27516_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram19_run0 0 0 5 9 (-85554001909617) false).map Grid.toRows)
private def box27516_13_gram19_left : Option (Grid 12) := box27516_13_gram19_leftRows.map Grid.ofRows
private theorem box27516_13_gram19_left_eq : splitChild? row27516Orientation.signs box27516_13_gram19_run0 0 0 5 9 (-85554001909617) false = box27516_13_gram19_left := by decide +kernel

private def box27516_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram19_run0 0 0 5 9 (-85554001909617) true).map Grid.toRows)
private def box27516_13_gram19_right : Option (Grid 12) := box27516_13_gram19_rightRows.map Grid.ofRows
private theorem box27516_13_gram19_right_eq : splitChild? row27516Orientation.signs box27516_13_gram19_run0 0 0 5 9 (-85554001909617) true = box27516_13_gram19_right := by decide +kernel

private def box27516_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram19_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_13_gram20_run0 : Option (Grid 12) := box27516_13_gram20_run0Rows.map Grid.ofRows
private theorem box27516_13_gram20_run0_eq : (box27516_13_gram19_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_13_gram20_run0 := by decide +kernel

private theorem box27516_13_gram20_run : box27516_13_gram19_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_13_gram20_run0 :=
  box27516_13_gram20_run0_eq

private def box27516_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram20_run0 0 0 1 9 (75327881441304) false).map Grid.toRows)
private def box27516_13_gram20_left : Option (Grid 12) := box27516_13_gram20_leftRows.map Grid.ofRows
private theorem box27516_13_gram20_left_eq : splitChild? row27516Orientation.signs box27516_13_gram20_run0 0 0 1 9 (75327881441304) false = box27516_13_gram20_left := by decide +kernel

private def box27516_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram20_run0 0 0 1 9 (75327881441304) true).map Grid.toRows)
private def box27516_13_gram20_right : Option (Grid 12) := box27516_13_gram20_rightRows.map Grid.ofRows
private theorem box27516_13_gram20_right_eq : splitChild? row27516Orientation.signs box27516_13_gram20_run0 0 0 1 9 (75327881441304) true = box27516_13_gram20_right := by decide +kernel

private def box27516_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram20_left.bind (run row27516Orientation.signs 32 0x408787a58593849370627691859175915391439180918741719097407540541075a8819471946094918485938493549370627691859153914391509140918741964190417190))).map Grid.toRows)
private def box27516_13_gram21_run0 : Option (Grid 12) := box27516_13_gram21_run0Rows.map Grid.ofRows
private theorem box27516_13_gram21_run0_eq : (box27516_13_gram20_left.bind (run row27516Orientation.signs 32 0x408787a58593849370627691859175915391439180918741719097407540541075a8819471946094918485938493549370627691859153914391509140918741964190417190)) = box27516_13_gram21_run0 := by decide +kernel

private def box27516_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram21_run0.bind (run row27516Orientation.signs 3 0x408787a58593))).map Grid.toRows)
private def box27516_13_gram21_run32 : Option (Grid 12) := box27516_13_gram21_run32Rows.map Grid.ofRows
private theorem box27516_13_gram21_run32_eq : (box27516_13_gram21_run0.bind (run row27516Orientation.signs 3 0x408787a58593)) = box27516_13_gram21_run32 := by decide +kernel

private theorem box27516_13_gram21_run : box27516_13_gram20_left.bind (run row27516Orientation.signs 35 0x408787a58593849370627691859175915391439180918741719097407540541075a8819471946094918485938493549370627691859153914391509140918741964190417190) = box27516_13_gram21_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x408787a58593849370627691859175915391439180918741719097407540541075a8819471946094918485938493549370627691859153914391509140918741964190417190 box27516_13_gram21_run0_eq (box27516_13_gram21_run32_eq)

def box27516_13_gram21 : Tree 12 := .close 35 0x408787a58593849370627691859175915391439180918741719097407540541075a8819471946094918485938493549370627691859153914391509140918741964190417190
private theorem box27516_13_gram21_checked : box27516_13_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram21_run (by decide +kernel)

private def box27516_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram20_right.bind (run row27516Orientation.signs 20 0x70627691874171906094706296416094617476919641719061747062769184917190819386439031))).map Grid.toRows)
private def box27516_13_gram22_run0 : Option (Grid 12) := box27516_13_gram22_run0Rows.map Grid.ofRows
private theorem box27516_13_gram22_run0_eq : (box27516_13_gram20_right.bind (run row27516Orientation.signs 20 0x70627691874171906094706296416094617476919641719061747062769184917190819386439031)) = box27516_13_gram22_run0 := by decide +kernel

private theorem box27516_13_gram22_run : box27516_13_gram20_right.bind (run row27516Orientation.signs 20 0x70627691874171906094706296416094617476919641719061747062769184917190819386439031) = box27516_13_gram22_run0 :=
  box27516_13_gram22_run0_eq

private def box27516_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram22_run0 0 0 5 9 (-95199286877499) false).map Grid.toRows)
private def box27516_13_gram22_left : Option (Grid 12) := box27516_13_gram22_leftRows.map Grid.ofRows
private theorem box27516_13_gram22_left_eq : splitChild? row27516Orientation.signs box27516_13_gram22_run0 0 0 5 9 (-95199286877499) false = box27516_13_gram22_left := by decide +kernel

private def box27516_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram22_run0 0 0 5 9 (-95199286877499) true).map Grid.toRows)
private def box27516_13_gram22_right : Option (Grid 12) := box27516_13_gram22_rightRows.map Grid.ofRows
private theorem box27516_13_gram22_right_eq : splitChild? row27516Orientation.signs box27516_13_gram22_run0 0 0 5 9 (-95199286877499) true = box27516_13_gram22_right := by decide +kernel

private theorem box27516_13_gram23_run : box27516_13_gram22_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram22_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram22_left

private def box27516_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram22_left 0 0 1 9 (84066612605668) false).map Grid.toRows)
private def box27516_13_gram23_left : Option (Grid 12) := box27516_13_gram23_leftRows.map Grid.ofRows
private theorem box27516_13_gram23_left_eq : splitChild? row27516Orientation.signs box27516_13_gram22_left 0 0 1 9 (84066612605668) false = box27516_13_gram23_left := by decide +kernel

private def box27516_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram22_left 0 0 1 9 (84066612605668) true).map Grid.toRows)
private def box27516_13_gram23_right : Option (Grid 12) := box27516_13_gram23_rightRows.map Grid.ofRows
private theorem box27516_13_gram23_right_eq : splitChild? row27516Orientation.signs box27516_13_gram22_left 0 0 1 9 (84066612605668) true = box27516_13_gram23_right := by decide +kernel

private def box27516_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram23_left.bind (run row27516Orientation.signs 27 0xa08787a5a0957095a9857594859154918091509187415031a97075a8a095a9857194859354938193a083859153914391809150919031))).map Grid.toRows)
private def box27516_13_gram24_run0 : Option (Grid 12) := box27516_13_gram24_run0Rows.map Grid.ofRows
private theorem box27516_13_gram24_run0_eq : (box27516_13_gram23_left.bind (run row27516Orientation.signs 27 0xa08787a5a0957095a9857594859154918091509187415031a97075a8a095a9857194859354938193a083859153914391809150919031)) = box27516_13_gram24_run0 := by decide +kernel

private theorem box27516_13_gram24_run : box27516_13_gram23_left.bind (run row27516Orientation.signs 27 0xa08787a5a0957095a9857594859154918091509187415031a97075a8a095a9857194859354938193a083859153914391809150919031) = box27516_13_gram24_run0 :=
  box27516_13_gram24_run0_eq

def box27516_13_gram24 : Tree 12 := .close 27 0xa08787a5a0957095a9857594859154918091509187415031a97075a8a095a9857194859354938193a083859153914391809150919031
private theorem box27516_13_gram24_checked : box27516_13_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram24_run (by decide +kernel)

private def box27516_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram23_right.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120a3986094a05470628691769184918091874196414031a4907190a970b1956094a6846174a0548193b093a0837062869176915491439180915091409190317190))).map Grid.toRows)
private def box27516_13_gram25_run0 : Option (Grid 12) := box27516_13_gram25_run0Rows.map Grid.ofRows
private theorem box27516_13_gram25_run0_eq : (box27516_13_gram23_right.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120a3986094a05470628691769184918091874196414031a4907190a970b1956094a6846174a0548193b093a0837062869176915491439180915091409190317190)) = box27516_13_gram25_run0 := by decide +kernel

private def box27516_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram25_run0.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120))).map Grid.toRows)
private def box27516_13_gram25_run32 : Option (Grid 12) := box27516_13_gram25_run32Rows.map Grid.ofRows
private theorem box27516_13_gram25_run32_eq : (box27516_13_gram25_run0.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120)) = box27516_13_gram25_run32 := by decide +kernel

private def box27516_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram25_run32.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098))).map Grid.toRows)
private def box27516_13_gram25_run64 : Option (Grid 12) := box27516_13_gram25_run64Rows.map Grid.ofRows
private theorem box27516_13_gram25_run64_eq : (box27516_13_gram25_run32.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098)) = box27516_13_gram25_run64 := by decide +kernel

private def box27516_13_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram25_run64.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3))).map Grid.toRows)
private def box27516_13_gram25_run96 : Option (Grid 12) := box27516_13_gram25_run96Rows.map Grid.ofRows
private theorem box27516_13_gram25_run96_eq : (box27516_13_gram25_run64.bind (run row27516Orientation.signs 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3)) = box27516_13_gram25_run96 := by decide +kernel

private theorem box27516_13_gram25_run : box27516_13_gram23_right.bind (run row27516Orientation.signs 128 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120a3986094a05470628691769184918091874196414031a4907190a970b1956094a6846174a0548193b093a0837062869176915491439180915091409190317190) = box27516_13_gram25_run96 :=
  run_from_eq row27516Orientation.signs 32 96 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120a3986094a05470628691769184918091874196414031a4907190a970b1956094a6846174a0548193b093a0837062869176915491439180915091409190317190 box27516_13_gram25_run0_eq (run_from_eq row27516Orientation.signs 32 64 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120 box27516_13_gram25_run32_eq (run_from_eq row27516Orientation.signs 32 32 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098 box27516_13_gram25_run64_eq (box27516_13_gram25_run96_eq)))

def box27516_13_gram25 : Tree 12 := .close 128 0xb291b261926192312130b12061203210b097b1a56094b7a3ba73b763a163b26132617341963163217190974021306120321073a8a398a198ba95a6956094a6b3b7a3a983b7637062769132618741964171902190a97097406120a39863946094a98370627691926196417341923171902190a9709740923061203210a398a098ba956094a983b762706276919281b26182619641864171902180a97097406120a398a0956094a9837062869176918261964186417190a9708270216097406120a3986094a05470628691769184918091874196414031a4907190a970b1956094a6846174a0548193b093a0837062869176915491439180915091409190317190
private theorem box27516_13_gram25_checked : box27516_13_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram25_run (by decide +kernel)

def box27516_13_gram23 : Tree 12 := .split 0 0x0 1 9 (84066612605668) box27516_13_gram24 box27516_13_gram25
private theorem box27516_13_gram23_checked : box27516_13_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram23_run box27516_13_gram23_left_eq box27516_13_gram23_right_eq box27516_13_gram24_checked box27516_13_gram25_checked

private def box27516_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram22_right.bind (run row27516Orientation.signs 15 0x98a5a9759764769175907190762070955091503175a8a985859385915391))).map Grid.toRows)
private def box27516_13_gram26_run0 : Option (Grid 12) := box27516_13_gram26_run0Rows.map Grid.ofRows
private theorem box27516_13_gram26_run0_eq : (box27516_13_gram22_right.bind (run row27516Orientation.signs 15 0x98a5a9759764769175907190762070955091503175a8a985859385915391)) = box27516_13_gram26_run0 := by decide +kernel

private theorem box27516_13_gram26_run : box27516_13_gram22_right.bind (run row27516Orientation.signs 15 0x98a5a9759764769175907190762070955091503175a8a985859385915391) = box27516_13_gram26_run0 :=
  box27516_13_gram26_run0_eq

def box27516_13_gram26 : Tree 12 := .close 15 0x98a5a9759764769175907190762070955091503175a8a985859385915391
private theorem box27516_13_gram26_checked : box27516_13_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram26_run (by decide +kernel)

def box27516_13_gram22 : Tree 12 := .split 20 0x70627691874171906094706296416094617476919641719061747062769184917190819386439031 5 9 (-95199286877499) box27516_13_gram23 box27516_13_gram26
private theorem box27516_13_gram22_checked : box27516_13_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram22_run box27516_13_gram22_left_eq box27516_13_gram22_right_eq box27516_13_gram23_checked box27516_13_gram26_checked

def box27516_13_gram20 : Tree 12 := .split 1 0x8593 1 9 (75327881441304) box27516_13_gram21 box27516_13_gram22
private theorem box27516_13_gram20_checked : box27516_13_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram20_run box27516_13_gram20_left_eq box27516_13_gram20_right_eq box27516_13_gram21_checked box27516_13_gram22_checked

private theorem box27516_13_gram27_run : box27516_13_gram19_right.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram19_right :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram19_right

private def box27516_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram19_right 0 0 1 9 (75327881441304) false).map Grid.toRows)
private def box27516_13_gram27_left : Option (Grid 12) := box27516_13_gram27_leftRows.map Grid.ofRows
private theorem box27516_13_gram27_left_eq : splitChild? row27516Orientation.signs box27516_13_gram19_right 0 0 1 9 (75327881441304) false = box27516_13_gram27_left := by decide +kernel

private def box27516_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram19_right 0 0 1 9 (75327881441304) true).map Grid.toRows)
private def box27516_13_gram27_right : Option (Grid 12) := box27516_13_gram27_rightRows.map Grid.ofRows
private theorem box27516_13_gram27_right_eq : splitChild? row27516Orientation.signs box27516_13_gram19_right 0 0 1 9 (75327881441304) true = box27516_13_gram27_right := by decide +kernel

private def box27516_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram27_left.bind (run row27516Orientation.signs 15 0x10b5b195b095b165617465b3b09376916591639153915091964190417190))).map Grid.toRows)
private def box27516_13_gram28_run0 : Option (Grid 12) := box27516_13_gram28_run0Rows.map Grid.ofRows
private theorem box27516_13_gram28_run0_eq : (box27516_13_gram27_left.bind (run row27516Orientation.signs 15 0x10b5b195b095b165617465b3b09376916591639153915091964190417190)) = box27516_13_gram28_run0 := by decide +kernel

private theorem box27516_13_gram28_run : box27516_13_gram27_left.bind (run row27516Orientation.signs 15 0x10b5b195b095b165617465b3b09376916591639153915091964190417190) = box27516_13_gram28_run0 :=
  box27516_13_gram28_run0_eq

def box27516_13_gram28 : Tree 12 := .close 15 0x10b5b195b095b165617465b3b09376916591639153915091964190417190
private theorem box27516_13_gram28_checked : box27516_13_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram28_run (by decide +kernel)

private def box27516_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram27_right.bind (run row27516Orientation.signs 18 0x519885a787a5859187417590719075a88593819370627691539150918741964190317190))).map Grid.toRows)
private def box27516_13_gram29_run0 : Option (Grid 12) := box27516_13_gram29_run0Rows.map Grid.ofRows
private theorem box27516_13_gram29_run0_eq : (box27516_13_gram27_right.bind (run row27516Orientation.signs 18 0x519885a787a5859187417590719075a88593819370627691539150918741964190317190)) = box27516_13_gram29_run0 := by decide +kernel

private theorem box27516_13_gram29_run : box27516_13_gram27_right.bind (run row27516Orientation.signs 18 0x519885a787a5859187417590719075a88593819370627691539150918741964190317190) = box27516_13_gram29_run0 :=
  box27516_13_gram29_run0_eq

def box27516_13_gram29 : Tree 12 := .close 18 0x519885a787a5859187417590719075a88593819370627691539150918741964190317190
private theorem box27516_13_gram29_checked : box27516_13_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram29_run (by decide +kernel)

def box27516_13_gram27 : Tree 12 := .split 0 0x0 1 9 (75327881441304) box27516_13_gram28 box27516_13_gram29
private theorem box27516_13_gram27_checked : box27516_13_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram27_run box27516_13_gram27_left_eq box27516_13_gram27_right_eq box27516_13_gram28_checked box27516_13_gram29_checked

def box27516_13_gram19 : Tree 12 := .split 16 0x6394609484938193706276914391403165b97194609491848493439196419041 5 9 (-85554001909617) box27516_13_gram20 box27516_13_gram27
theorem box27516_13_gram19_checked : box27516_13_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram19_run box27516_13_gram19_left_eq box27516_13_gram19_right_eq box27516_13_gram20_checked box27516_13_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
