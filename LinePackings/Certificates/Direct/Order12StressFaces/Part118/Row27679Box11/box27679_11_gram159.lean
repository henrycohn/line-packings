module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram149_right.bind (run row27679Orientation.signs 2 0x91437341))).map Grid.toRows)
private def box27679_11_gram159_run0 : Option (Grid 12) := box27679_11_gram159_run0Rows.map Grid.ofRows
private theorem box27679_11_gram159_run0_eq : (box27679_11_gram149_right.bind (run row27679Orientation.signs 2 0x91437341)) = box27679_11_gram159_run0 := by decide +kernel

private theorem box27679_11_gram159_run : box27679_11_gram149_right.bind (run row27679Orientation.signs 2 0x91437341) = box27679_11_gram159_run0 :=
  box27679_11_gram159_run0_eq

private def box27679_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram159_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27679_11_gram159_left : Option (Grid 12) := box27679_11_gram159_leftRows.map Grid.ofRows
private theorem box27679_11_gram159_left_eq : splitChild? row27679Orientation.signs box27679_11_gram159_run0 0 0 1 7 (-70895121175414) false = box27679_11_gram159_left := by decide +kernel

private def box27679_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram159_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27679_11_gram159_right : Option (Grid 12) := box27679_11_gram159_rightRows.map Grid.ofRows
private theorem box27679_11_gram159_right_eq : splitChild? row27679Orientation.signs box27679_11_gram159_run0 0 0 1 7 (-70895121175414) true = box27679_11_gram159_right := by decide +kernel

private def box27679_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram159_left.bind (run row27679Orientation.signs 7 0xa897756376539871974173417031))).map Grid.toRows)
private def box27679_11_gram160_run0 : Option (Grid 12) := box27679_11_gram160_run0Rows.map Grid.ofRows
private theorem box27679_11_gram160_run0_eq : (box27679_11_gram159_left.bind (run row27679Orientation.signs 7 0xa897756376539871974173417031)) = box27679_11_gram160_run0 := by decide +kernel

private theorem box27679_11_gram160_run : box27679_11_gram159_left.bind (run row27679Orientation.signs 7 0xa897756376539871974173417031) = box27679_11_gram160_run0 :=
  box27679_11_gram160_run0_eq

private def box27679_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram160_run0 0 0 3 4 (141421893106339) false).map Grid.toRows)
private def box27679_11_gram160_left : Option (Grid 12) := box27679_11_gram160_leftRows.map Grid.ofRows
private theorem box27679_11_gram160_left_eq : splitChild? row27679Orientation.signs box27679_11_gram160_run0 0 0 3 4 (141421893106339) false = box27679_11_gram160_left := by decide +kernel

private def box27679_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram160_run0 0 0 3 4 (141421893106339) true).map Grid.toRows)
private def box27679_11_gram160_right : Option (Grid 12) := box27679_11_gram160_rightRows.map Grid.ofRows
private theorem box27679_11_gram160_right_eq : splitChild? row27679Orientation.signs box27679_11_gram160_run0 0 0 3 4 (141421893106339) true = box27679_11_gram160_right := by decide +kernel

private def box27679_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram160_left.bind (run row27679Orientation.signs 32 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a38573a073504395718571547185baa897a397619775a38193a97398737632b7819871b57197413270a397a387b193817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram161_run0 : Option (Grid 12) := box27679_11_gram161_run0Rows.map Grid.ofRows
private theorem box27679_11_gram161_run0_eq : (box27679_11_gram160_left.bind (run row27679Orientation.signs 32 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a38573a073504395718571547185baa897a397619775a38193a97398737632b7819871b57197413270a397a387b193817380739843914390438043734170414031)) = box27679_11_gram161_run0 := by decide +kernel

private def box27679_11_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram161_run0.bind (run row27679Orientation.signs 26 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a3))).map Grid.toRows)
private def box27679_11_gram161_run32 : Option (Grid 12) := box27679_11_gram161_run32Rows.map Grid.ofRows
private theorem box27679_11_gram161_run32_eq : (box27679_11_gram161_run0.bind (run row27679Orientation.signs 26 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a3)) = box27679_11_gram161_run32 := by decide +kernel

private theorem box27679_11_gram161_run : box27679_11_gram160_left.bind (run row27679Orientation.signs 58 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a38573a073504395718571547185baa897a397619775a38193a97398737632b7819871b57197413270a397a387b193817380739843914390438043734170414031) = box27679_11_gram161_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a38573a073504395718571547185baa897a397619775a38193a97398737632b7819871b57197413270a397a387b193817380739843914390438043734170414031 box27679_11_gram161_run0_eq (box27679_11_gram161_run32_eq)

private def box27679_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram161_run32 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram161_left : Option (Grid 12) := box27679_11_gram161_leftRows.map Grid.ofRows
private theorem box27679_11_gram161_left_eq : splitChild? row27679Orientation.signs box27679_11_gram161_run32 0 0 1 7 (-75435036252446) false = box27679_11_gram161_left := by decide +kernel

private def box27679_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram161_run32 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram161_right : Option (Grid 12) := box27679_11_gram161_rightRows.map Grid.ofRows
private theorem box27679_11_gram161_right_eq : splitChild? row27679Orientation.signs box27679_11_gram161_run32 0 0 1 7 (-75435036252446) true = box27679_11_gram161_right := by decide +kernel

private def box27679_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram161_left.bind (run row27679Orientation.signs 32 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a4718471547153417031b490a490327085ba86b9b398a387a187a087a395a095b184b08475a38193b683a973a873987386738073a8718671b571957154719741734153417041))).map Grid.toRows)
private def box27679_11_gram162_run0 : Option (Grid 12) := box27679_11_gram162_run0Rows.map Grid.ofRows
private theorem box27679_11_gram162_run0_eq : (box27679_11_gram161_left.bind (run row27679Orientation.signs 32 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a4718471547153417031b490a490327085ba86b9b398a387a187a087a395a095b184b08475a38193b683a973a873987386738073a8718671b571957154719741734153417041)) = box27679_11_gram162_run0 := by decide +kernel

private def box27679_11_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram162_run0.bind (run row27679Orientation.signs 32 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a47184715471))).map Grid.toRows)
private def box27679_11_gram162_run32 : Option (Grid 12) := box27679_11_gram162_run32Rows.map Grid.ofRows
private theorem box27679_11_gram162_run32_eq : (box27679_11_gram162_run0.bind (run row27679Orientation.signs 32 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a47184715471)) = box27679_11_gram162_run32 := by decide +kernel

private def box27679_11_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram162_run32.bind (run row27679Orientation.signs 28 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471))).map Grid.toRows)
private def box27679_11_gram162_run64 : Option (Grid 12) := box27679_11_gram162_run64Rows.map Grid.ofRows
private theorem box27679_11_gram162_run64_eq : (box27679_11_gram162_run32.bind (run row27679Orientation.signs 28 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471)) = box27679_11_gram162_run64 := by decide +kernel

private theorem box27679_11_gram162_run : box27679_11_gram161_left.bind (run row27679Orientation.signs 92 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a4718471547153417031b490a490327085ba86b9b398a387a187a087a395a095b184b08475a38193b683a973a873987386738073a8718671b571957154719741734153417041) = box27679_11_gram162_run64 :=
  run_from_eq row27679Orientation.signs 32 60 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a4718471547153417031b490a490327085ba86b9b398a387a187a087a395a095b184b08475a38193b683a973a873987386738073a8718671b571957154719741734153417041 box27679_11_gram162_run0_eq (run_from_eq row27679Orientation.signs 32 28 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a47184715471 box27679_11_gram162_run32_eq (box27679_11_gram162_run64_eq))

def box27679_11_gram162 : Tree 12 := .close 92 0x90b8b09680b460b4b684b084b06480736072706276818671b490649060b984a764856175b084b06475a3607276327681b67186718571a471647154715371b490a490327085ba84a76197a087759661a57695a395a0956485a175b08475a3b193a973a873a6738673857380737632b7819571a4718471547153417031b490a490327085ba86b9b398a387a187a087a395a095b184b08475a38193b683a973a873987386738073a8718671b571957154719741734153417041
private theorem box27679_11_gram162_checked : box27679_11_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram161_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram162_run (by decide +kernel)

private def box27679_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram161_right.bind (run row27679Orientation.signs 32 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084a17475a3a673217380737632b781a4717031a4909270327086b984a7a397a387a187a087a095b683a973987386738173807386719571a4719741734153417041))).map Grid.toRows)
private def box27679_11_gram163_run0 : Option (Grid 12) := box27679_11_gram163_run0Rows.map Grid.ofRows
private theorem box27679_11_gram163_run0_eq : (box27679_11_gram161_right.bind (run row27679Orientation.signs 32 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084a17475a3a673217380737632b781a4717031a4909270327086b984a7a397a387a187a087a095b683a973987386738173807386719571a4719741734153417041)) = box27679_11_gram163_run0 := by decide +kernel

private def box27679_11_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram163_run0.bind (run row27679Orientation.signs 32 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084))).map Grid.toRows)
private def box27679_11_gram163_run32 : Option (Grid 12) := box27679_11_gram163_run32Rows.map Grid.ofRows
private theorem box27679_11_gram163_run32_eq : (box27679_11_gram163_run0.bind (run row27679Orientation.signs 32 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084)) = box27679_11_gram163_run32 := by decide +kernel

private def box27679_11_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram163_run32.bind (run row27679Orientation.signs 9 0x827182b02160813080b960b96197b296b096))).map Grid.toRows)
private def box27679_11_gram163_run64 : Option (Grid 12) := box27679_11_gram163_run64Rows.map Grid.ofRows
private theorem box27679_11_gram163_run64_eq : (box27679_11_gram163_run32.bind (run row27679Orientation.signs 9 0x827182b02160813080b960b96197b296b096)) = box27679_11_gram163_run64 := by decide +kernel

private theorem box27679_11_gram163_run : box27679_11_gram161_right.bind (run row27679Orientation.signs 73 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084a17475a3a673217380737632b781a4717031a4909270327086b984a7a397a387a187a087a095b683a973987386738173807386719571a4719741734153417041) = box27679_11_gram163_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084a17475a3a673217380737632b781a4717031a4909270327086b984a7a397a387a187a087a095b683a973987386738173807386719571a4719741734153417041 box27679_11_gram163_run0_eq (run_from_eq row27679Orientation.signs 32 9 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084 box27679_11_gram163_run32_eq (box27679_11_gram163_run64_eq))

def box27679_11_gram163 : Tree 12 := .close 73 0x827182b02160813080b960b96197b296b09661a5a1759265b284b084b0646083a673827352738072607276327681b281b67186719571647182614231b4909270327084a761977596b2965296957661a5b084a17475a3a673217380737632b781a4717031a4909270327086b984a7a397a387a187a087a095b683a973987386738173807386719571a4719741734153417041
private theorem box27679_11_gram163_checked : box27679_11_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram161_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram163_run (by decide +kernel)

def box27679_11_gram161 : Tree 12 := .split 58 0x86b984a7a3959571a471547175a353415471a387a187a395a17575a3a973a871b6719571a490a387a187a087a895a095a17575a38573a073504395718571547185baa897a397619775a38193a97398737632b7819871b57197413270a397a387b193817380739843914390438043734170414031 1 7 (-75435036252446) box27679_11_gram162 box27679_11_gram163
private theorem box27679_11_gram161_checked : box27679_11_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram160_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram161_run box27679_11_gram161_left_eq box27679_11_gram161_right_eq box27679_11_gram162_checked box27679_11_gram163_checked

private def box27679_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram160_right.bind (run row27679Orientation.signs 32 0x5471a387a187a89575a3a973857395718571534185baa387a89575a3a973b57195718571547185baa38775a3b571a897a39775a3b781987197413270a397a387b184b19381938173984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram164_run0 : Option (Grid 12) := box27679_11_gram164_run0Rows.map Grid.ofRows
private theorem box27679_11_gram164_run0_eq : (box27679_11_gram160_right.bind (run row27679Orientation.signs 32 0x5471a387a187a89575a3a973857395718571534185baa387a89575a3a973b57195718571547185baa38775a3b571a897a39775a3b781987197413270a397a387b184b19381938173984391439043734170414031)) = box27679_11_gram164_run0 := by decide +kernel

private def box27679_11_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram164_run0.bind (run row27679Orientation.signs 10 0x5471a387a187a89575a3a9738573957185715341))).map Grid.toRows)
private def box27679_11_gram164_run32 : Option (Grid 12) := box27679_11_gram164_run32Rows.map Grid.ofRows
private theorem box27679_11_gram164_run32_eq : (box27679_11_gram164_run0.bind (run row27679Orientation.signs 10 0x5471a387a187a89575a3a9738573957185715341)) = box27679_11_gram164_run32 := by decide +kernel

private theorem box27679_11_gram164_run : box27679_11_gram160_right.bind (run row27679Orientation.signs 42 0x5471a387a187a89575a3a973857395718571534185baa387a89575a3a973b57195718571547185baa38775a3b571a897a39775a3b781987197413270a397a387b184b19381938173984391439043734170414031) = box27679_11_gram164_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x5471a387a187a89575a3a973857395718571534185baa387a89575a3a973b57195718571547185baa38775a3b571a897a39775a3b781987197413270a397a387b184b19381938173984391439043734170414031 box27679_11_gram164_run0_eq (box27679_11_gram164_run32_eq)

private def box27679_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram164_run32 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27679_11_gram164_left : Option (Grid 12) := box27679_11_gram164_leftRows.map Grid.ofRows
private theorem box27679_11_gram164_left_eq : splitChild? row27679Orientation.signs box27679_11_gram164_run32 0 0 1 7 (-75435036252446) false = box27679_11_gram164_left := by decide +kernel

private def box27679_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram164_run32 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27679_11_gram164_right : Option (Grid 12) := box27679_11_gram164_rightRows.map Grid.ofRows
private theorem box27679_11_gram164_right_eq : splitChild? row27679Orientation.signs box27679_11_gram164_run32 0 0 1 7 (-75435036252446) true = box27679_11_gram164_right := by decide +kernel

private def box27679_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram164_left.bind (run row27679Orientation.signs 25 0x7541543153a77596a37575a3763295715371327053a7759675a376329571534170313270a397a38775a35471974173417041))).map Grid.toRows)
private def box27679_11_gram165_run0 : Option (Grid 12) := box27679_11_gram165_run0Rows.map Grid.ofRows
private theorem box27679_11_gram165_run0_eq : (box27679_11_gram164_left.bind (run row27679Orientation.signs 25 0x7541543153a77596a37575a3763295715371327053a7759675a376329571534170313270a397a38775a35471974173417041)) = box27679_11_gram165_run0 := by decide +kernel

private theorem box27679_11_gram165_run : box27679_11_gram164_left.bind (run row27679Orientation.signs 25 0x7541543153a77596a37575a3763295715371327053a7759675a376329571534170313270a397a38775a35471974173417041) = box27679_11_gram165_run0 :=
  box27679_11_gram165_run0_eq

def box27679_11_gram165 : Tree 12 := .close 25 0x7541543153a77596a37575a3763295715371327053a7759675a376329571534170313270a397a38775a35471974173417041
private theorem box27679_11_gram165_checked : box27679_11_gram165.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram165_run (by decide +kernel)

private def box27679_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram164_right.bind (run row27679Orientation.signs 32 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a7619775965296957661a5a16575a352a3a673a2737632b671957153415041703192703270a3976197a387a18775a38193987381737632b781a87154719741734153417041))).map Grid.toRows)
private def box27679_11_gram166_run0 : Option (Grid 12) := box27679_11_gram166_run0Rows.map Grid.ofRows
private theorem box27679_11_gram166_run0_eq : (box27679_11_gram164_right.bind (run row27679Orientation.signs 32 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a7619775965296957661a5a16575a352a3a673a2737632b671957153415041703192703270a3976197a387a18775a38193987381737632b781a87154719741734153417041)) = box27679_11_gram166_run0 := by decide +kernel

private def box27679_11_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram166_run0.bind (run row27679Orientation.signs 24 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a761977596))).map Grid.toRows)
private def box27679_11_gram166_run32 : Option (Grid 12) := box27679_11_gram166_run32Rows.map Grid.ofRows
private theorem box27679_11_gram166_run32_eq : (box27679_11_gram166_run0.bind (run row27679Orientation.signs 24 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a761977596)) = box27679_11_gram166_run32 := by decide +kernel

private theorem box27679_11_gram166_run : box27679_11_gram164_right.bind (run row27679Orientation.signs 56 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a7619775965296957661a5a16575a352a3a673a2737632b671957153415041703192703270a3976197a387a18775a38193987381737632b781a87154719741734153417041) = box27679_11_gram166_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a7619775965296957661a5a16575a352a3a673a2737632b671957153415041703192703270a3976197a387a18775a38193987381737632b781a87154719741734153417041 box27679_11_gram166_run0_eq (box27679_11_gram166_run32_eq)

def box27679_11_gram166 : Tree 12 := .close 56 0x5096957676959765609475a350436072a3527632768186719571647154715371765164315031327086b953a7619775965296957661a5a16575a352a3a673a2737632b671957153415041703192703270a3976197a387a18775a38193987381737632b781a87154719741734153417041
private theorem box27679_11_gram166_checked : box27679_11_gram166.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram164_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram166_run (by decide +kernel)

def box27679_11_gram164 : Tree 12 := .split 42 0x5471a387a187a89575a3a973857395718571534185baa387a89575a3a973b57195718571547185baa38775a3b571a897a39775a3b781987197413270a397a387b184b19381938173984391439043734170414031 1 7 (-75435036252446) box27679_11_gram165 box27679_11_gram166
private theorem box27679_11_gram164_checked : box27679_11_gram164.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram160_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram164_run box27679_11_gram164_left_eq box27679_11_gram164_right_eq box27679_11_gram165_checked box27679_11_gram166_checked

def box27679_11_gram160 : Tree 12 := .split 7 0xa897756376539871974173417031 3 4 (141421893106339) box27679_11_gram161 box27679_11_gram164
private theorem box27679_11_gram160_checked : box27679_11_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram159_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram160_run box27679_11_gram160_left_eq box27679_11_gram160_right_eq box27679_11_gram161_checked box27679_11_gram164_checked

private def box27679_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram159_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031))).map Grid.toRows)
private def box27679_11_gram167_run0 : Option (Grid 12) := box27679_11_gram167_run0Rows.map Grid.ofRows
private theorem box27679_11_gram167_run0_eq : (box27679_11_gram159_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031)) = box27679_11_gram167_run0 := by decide +kernel

private theorem box27679_11_gram167_run : box27679_11_gram159_right.bind (run row27679Orientation.signs 10 0xb57175a3a387a8b7a3977653b781974173417031) = box27679_11_gram167_run0 :=
  box27679_11_gram167_run0_eq

private def box27679_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram167_run0 0 0 3 4 (141421893106339) false).map Grid.toRows)
private def box27679_11_gram167_left : Option (Grid 12) := box27679_11_gram167_leftRows.map Grid.ofRows
private theorem box27679_11_gram167_left_eq : splitChild? row27679Orientation.signs box27679_11_gram167_run0 0 0 3 4 (141421893106339) false = box27679_11_gram167_left := by decide +kernel

private def box27679_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram167_run0 0 0 3 4 (141421893106339) true).map Grid.toRows)
private def box27679_11_gram167_right : Option (Grid 12) := box27679_11_gram167_rightRows.map Grid.ofRows
private theorem box27679_11_gram167_right_eq : splitChild? row27679Orientation.signs box27679_11_gram167_run0 0 0 3 4 (141421893106339) true = box27679_11_gram167_right := by decide +kernel

private def box27679_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram167_left.bind (run row27679Orientation.signs 25 0xa3976197a387a187a895a17575a3a9737632b7819871957185719741327085baa387b1938173984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram168_run0 : Option (Grid 12) := box27679_11_gram168_run0Rows.map Grid.ofRows
private theorem box27679_11_gram168_run0_eq : (box27679_11_gram167_left.bind (run row27679Orientation.signs 25 0xa3976197a387a187a895a17575a3a9737632b7819871957185719741327085baa387b1938173984391439043734170414031)) = box27679_11_gram168_run0 := by decide +kernel

private theorem box27679_11_gram168_run : box27679_11_gram167_left.bind (run row27679Orientation.signs 25 0xa3976197a387a187a895a17575a3a9737632b7819871957185719741327085baa387b1938173984391439043734170414031) = box27679_11_gram168_run0 :=
  box27679_11_gram168_run0_eq

private def box27679_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram168_run0 0 0 1 7 (-66355206098383) false).map Grid.toRows)
private def box27679_11_gram168_left : Option (Grid 12) := box27679_11_gram168_leftRows.map Grid.ofRows
private theorem box27679_11_gram168_left_eq : splitChild? row27679Orientation.signs box27679_11_gram168_run0 0 0 1 7 (-66355206098383) false = box27679_11_gram168_left := by decide +kernel

private def box27679_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram168_run0 0 0 1 7 (-66355206098383) true).map Grid.toRows)
private def box27679_11_gram168_right : Option (Grid 12) := box27679_11_gram168_rightRows.map Grid.ofRows
private theorem box27679_11_gram168_right_eq : splitChild? row27679Orientation.signs box27679_11_gram168_run0 0 0 1 7 (-66355206098383) true = box27679_11_gram168_right := by decide +kernel

private def box27679_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram168_left.bind (run row27679Orientation.signs 32 0x5096957675a36083807350436372607276327681867195715471537132707596957661a5a17475a3a6737632957153417031a490327086b9a397a097a387a187a08775a3987381738073a871b6715471974173417041))).map Grid.toRows)
private def box27679_11_gram169_run0 : Option (Grid 12) := box27679_11_gram169_run0Rows.map Grid.ofRows
private theorem box27679_11_gram169_run0_eq : (box27679_11_gram168_left.bind (run row27679Orientation.signs 32 0x5096957675a36083807350436372607276327681867195715471537132707596957661a5a17475a3a6737632957153417031a490327086b9a397a097a387a187a08775a3987381738073a871b6715471974173417041)) = box27679_11_gram169_run0 := by decide +kernel

private def box27679_11_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram169_run0.bind (run row27679Orientation.signs 11 0x5096957675a360838073504363726072763276818671))).map Grid.toRows)
private def box27679_11_gram169_run32 : Option (Grid 12) := box27679_11_gram169_run32Rows.map Grid.ofRows
private theorem box27679_11_gram169_run32_eq : (box27679_11_gram169_run0.bind (run row27679Orientation.signs 11 0x5096957675a360838073504363726072763276818671)) = box27679_11_gram169_run32 := by decide +kernel

private theorem box27679_11_gram169_run : box27679_11_gram168_left.bind (run row27679Orientation.signs 43 0x5096957675a36083807350436372607276327681867195715471537132707596957661a5a17475a3a6737632957153417031a490327086b9a397a097a387a187a08775a3987381738073a871b6715471974173417041) = box27679_11_gram169_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x5096957675a36083807350436372607276327681867195715471537132707596957661a5a17475a3a6737632957153417031a490327086b9a397a097a387a187a08775a3987381738073a871b6715471974173417041 box27679_11_gram169_run0_eq (box27679_11_gram169_run32_eq)

def box27679_11_gram169 : Tree 12 := .close 43 0x5096957675a36083807350436372607276327681867195715471537132707596957661a5a17475a3a6737632957153417031a490327086b9a397a097a387a187a08775a3987381738073a871b6715471974173417041
private theorem box27679_11_gram169_checked : box27679_11_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram168_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram169_run (by decide +kernel)

private def box27679_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram168_right.bind (run row27679Orientation.signs 21 0x10636072768186716371603161a5a6737632327086b9a397a1976197a18798738173b671974173417041))).map Grid.toRows)
private def box27679_11_gram170_run0 : Option (Grid 12) := box27679_11_gram170_run0Rows.map Grid.ofRows
private theorem box27679_11_gram170_run0_eq : (box27679_11_gram168_right.bind (run row27679Orientation.signs 21 0x10636072768186716371603161a5a6737632327086b9a397a1976197a18798738173b671974173417041)) = box27679_11_gram170_run0 := by decide +kernel

private theorem box27679_11_gram170_run : box27679_11_gram168_right.bind (run row27679Orientation.signs 21 0x10636072768186716371603161a5a6737632327086b9a397a1976197a18798738173b671974173417041) = box27679_11_gram170_run0 :=
  box27679_11_gram170_run0_eq

def box27679_11_gram170 : Tree 12 := .close 21 0x10636072768186716371603161a5a6737632327086b9a397a1976197a18798738173b671974173417041
private theorem box27679_11_gram170_checked : box27679_11_gram170.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram168_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram170_run (by decide +kernel)

def box27679_11_gram168 : Tree 12 := .split 25 0xa3976197a387a187a895a17575a3a9737632b7819871957185719741327085baa387b1938173984391439043734170414031 1 7 (-66355206098383) box27679_11_gram169 box27679_11_gram170
private theorem box27679_11_gram168_checked : box27679_11_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram167_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram168_run box27679_11_gram168_left_eq box27679_11_gram168_right_eq box27679_11_gram169_checked box27679_11_gram170_checked

private def box27679_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram167_right.bind (run row27679Orientation.signs 24 0xa187a895a9739571857185baa387a895a17575a3a9739871957185719741327085baa397a38798439143734170414031))).map Grid.toRows)
private def box27679_11_gram171_run0 : Option (Grid 12) := box27679_11_gram171_run0Rows.map Grid.ofRows
private theorem box27679_11_gram171_run0_eq : (box27679_11_gram167_right.bind (run row27679Orientation.signs 24 0xa187a895a9739571857185baa387a895a17575a3a9739871957185719741327085baa397a38798439143734170414031)) = box27679_11_gram171_run0 := by decide +kernel

private theorem box27679_11_gram171_run : box27679_11_gram167_right.bind (run row27679Orientation.signs 24 0xa187a895a9739571857185baa387a895a17575a3a9739871957185719741327085baa397a38798439143734170414031) = box27679_11_gram171_run0 :=
  box27679_11_gram171_run0_eq

private def box27679_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram171_run0 0 0 1 7 (-66355206098383) false).map Grid.toRows)
private def box27679_11_gram171_left : Option (Grid 12) := box27679_11_gram171_leftRows.map Grid.ofRows
private theorem box27679_11_gram171_left_eq : splitChild? row27679Orientation.signs box27679_11_gram171_run0 0 0 1 7 (-66355206098383) false = box27679_11_gram171_left := by decide +kernel

private def box27679_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram171_run0 0 0 1 7 (-66355206098383) true).map Grid.toRows)
private def box27679_11_gram171_right : Option (Grid 12) := box27679_11_gram171_rightRows.map Grid.ofRows
private theorem box27679_11_gram171_right_eq : splitChild? row27679Orientation.signs box27679_11_gram171_run0 0 0 1 7 (-66355206098383) true = box27679_11_gram171_right := by decide +kernel

private def box27679_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram171_left.bind (run row27679Orientation.signs 17 0x70627691603161a5a165a67376323270a3976197a18781737632a871974173417041))).map Grid.toRows)
private def box27679_11_gram172_run0 : Option (Grid 12) := box27679_11_gram172_run0Rows.map Grid.ofRows
private theorem box27679_11_gram172_run0_eq : (box27679_11_gram171_left.bind (run row27679Orientation.signs 17 0x70627691603161a5a165a67376323270a3976197a18781737632a871974173417041)) = box27679_11_gram172_run0 := by decide +kernel

private theorem box27679_11_gram172_run : box27679_11_gram171_left.bind (run row27679Orientation.signs 17 0x70627691603161a5a165a67376323270a3976197a18781737632a871974173417041) = box27679_11_gram172_run0 :=
  box27679_11_gram172_run0_eq

def box27679_11_gram172 : Tree 12 := .close 17 0x70627691603161a5a165a67376323270a3976197a18781737632a871974173417041
private theorem box27679_11_gram172_checked : box27679_11_gram172.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram171_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram172_run (by decide +kernel)

private def box27679_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram171_right.bind (run row27679Orientation.signs 14 0x719661a5a165a673617376323270a397a1878173a871974173417041))).map Grid.toRows)
private def box27679_11_gram173_run0 : Option (Grid 12) := box27679_11_gram173_run0Rows.map Grid.ofRows
private theorem box27679_11_gram173_run0_eq : (box27679_11_gram171_right.bind (run row27679Orientation.signs 14 0x719661a5a165a673617376323270a397a1878173a871974173417041)) = box27679_11_gram173_run0 := by decide +kernel

private theorem box27679_11_gram173_run : box27679_11_gram171_right.bind (run row27679Orientation.signs 14 0x719661a5a165a673617376323270a397a1878173a871974173417041) = box27679_11_gram173_run0 :=
  box27679_11_gram173_run0_eq

def box27679_11_gram173 : Tree 12 := .close 14 0x719661a5a165a673617376323270a397a1878173a871974173417041
private theorem box27679_11_gram173_checked : box27679_11_gram173.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram171_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram173_run (by decide +kernel)

def box27679_11_gram171 : Tree 12 := .split 24 0xa187a895a9739571857185baa387a895a17575a3a9739871957185719741327085baa397a38798439143734170414031 1 7 (-66355206098383) box27679_11_gram172 box27679_11_gram173
private theorem box27679_11_gram171_checked : box27679_11_gram171.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram171_run box27679_11_gram171_left_eq box27679_11_gram171_right_eq box27679_11_gram172_checked box27679_11_gram173_checked

def box27679_11_gram167 : Tree 12 := .split 10 0xb57175a3a387a8b7a3977653b781974173417031 3 4 (141421893106339) box27679_11_gram168 box27679_11_gram171
private theorem box27679_11_gram167_checked : box27679_11_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram167_run box27679_11_gram167_left_eq box27679_11_gram167_right_eq box27679_11_gram168_checked box27679_11_gram171_checked

def box27679_11_gram159 : Tree 12 := .split 2 0x91437341 1 7 (-70895121175414) box27679_11_gram160 box27679_11_gram167
theorem box27679_11_gram159_checked : box27679_11_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram149_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram159_run box27679_11_gram159_left_eq box27679_11_gram159_right_eq box27679_11_gram160_checked box27679_11_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
