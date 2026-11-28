module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram225
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram267
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram286
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram314
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram321
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram328
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram335
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram374
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram394
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram411
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram430
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram431
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.box30328_18_gram444

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_18_gram10 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (92309950884086) box30328_18_gram11 box30328_18_gram22
private theorem box30328_18_gram10_checked : box30328_18_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram10_run box30328_18_gram10_left_eq box30328_18_gram10_right_eq box30328_18_gram11_checked box30328_18_gram22_checked

def box30328_18_gram9 : Tree 12 := .split 1 0x7230 5 7 (-164549377530908) box30328_18_gram10 box30328_18_gram39
private theorem box30328_18_gram9_checked : box30328_18_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram9_run box30328_18_gram9_left_eq box30328_18_gram9_right_eq box30328_18_gram10_checked box30328_18_gram39_checked

def box30328_18_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (69312436210029) box30328_18_gram6 box30328_18_gram9
private theorem box30328_18_gram5_checked : box30328_18_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram5_run box30328_18_gram5_left_eq box30328_18_gram5_right_eq box30328_18_gram6_checked box30328_18_gram9_checked

def box30328_18_gram3 : Tree 12 := .split 0 0x0 0 5 (69312436210029) box30328_18_gram4 box30328_18_gram5
private theorem box30328_18_gram3_checked : box30328_18_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram3_run box30328_18_gram3_left_eq box30328_18_gram3_right_eq box30328_18_gram4_checked box30328_18_gram5_checked

def box30328_18_gram2 : Tree 12 := .split 0 0x0 5 7 (-121801230807441) box30328_18_gram3 box30328_18_gram52
private theorem box30328_18_gram2_checked : box30328_18_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram2_run box30328_18_gram2_left_eq box30328_18_gram2_right_eq box30328_18_gram3_checked box30328_18_gram52_checked

def box30328_18_gram59 : Tree 12 := .split 1 0x8073 5 7 (-164549377530908) box30328_18_gram60 box30328_18_gram79
private theorem box30328_18_gram59_checked : box30328_18_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram59_run box30328_18_gram59_left_eq box30328_18_gram59_right_eq box30328_18_gram60_checked box30328_18_gram79_checked

def box30328_18_gram58 : Tree 12 := .split 0 0x0 0 7 (161302494906259) box30328_18_gram59 box30328_18_gram98
private theorem box30328_18_gram58_checked : box30328_18_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram58_run box30328_18_gram58_left_eq box30328_18_gram58_right_eq box30328_18_gram59_checked box30328_18_gram98_checked

def box30328_18_gram56 : Tree 12 := .split 6 0x72a6a67272a6a67272a6a672 0 5 (69312436210029) box30328_18_gram57 box30328_18_gram58
private theorem box30328_18_gram56_checked : box30328_18_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram56_run box30328_18_gram56_left_eq box30328_18_gram56_right_eq box30328_18_gram57_checked box30328_18_gram58_checked

def box30328_18_gram55 : Tree 12 := .split 4 0x72a6a073a6727230 5 7 (-121801230807441) box30328_18_gram56 box30328_18_gram99
private theorem box30328_18_gram55_checked : box30328_18_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram55_run box30328_18_gram55_left_eq box30328_18_gram55_right_eq box30328_18_gram56_checked box30328_18_gram99_checked

def box30328_18_gram1 : Tree 12 := .split 1 0xb051 0 7 (115307465558144) box30328_18_gram2 box30328_18_gram55
private theorem box30328_18_gram1_checked : box30328_18_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram1_run box30328_18_gram1_left_eq box30328_18_gram1_right_eq box30328_18_gram2_checked box30328_18_gram55_checked

def box30328_18_gram131 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram132 box30328_18_gram145
private theorem box30328_18_gram131_checked : box30328_18_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram130_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram131_run box30328_18_gram131_left_eq box30328_18_gram131_right_eq box30328_18_gram132_checked box30328_18_gram145_checked

def box30328_18_gram130 : Tree 12 := .split 2 0xa1b5ba75 0 5 (138304980232201) box30328_18_gram131 box30328_18_gram166
private theorem box30328_18_gram130_checked : box30328_18_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram130_run box30328_18_gram130_left_eq box30328_18_gram130_right_eq box30328_18_gram131_checked box30328_18_gram166_checked

def box30328_18_gram129 : Tree 12 := .split 0 0x0 5 7 (-164549377530908) box30328_18_gram130 box30328_18_gram195
private theorem box30328_18_gram129_checked : box30328_18_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram129_run box30328_18_gram129_left_eq box30328_18_gram129_right_eq box30328_18_gram130_checked box30328_18_gram195_checked

def box30328_18_gram113 : Tree 12 := .split 0 0x0 0 7 (69312436210029) box30328_18_gram114 box30328_18_gram129
private theorem box30328_18_gram113_checked : box30328_18_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram113_run box30328_18_gram113_left_eq box30328_18_gram113_right_eq box30328_18_gram114_checked box30328_18_gram129_checked

def box30328_18_gram224 : Tree 12 := .split 7 0x71a5a05172b5a1b571b5b2a5ba75 0 5 (184300009580316) box30328_18_gram225 box30328_18_gram236
private theorem box30328_18_gram224_checked : box30328_18_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram224_run box30328_18_gram224_left_eq box30328_18_gram224_right_eq box30328_18_gram225_checked box30328_18_gram236_checked

def box30328_18_gram223 : Tree 12 := .split 0 0x0 5 7 (-164549377530908) box30328_18_gram224 box30328_18_gram247
private theorem box30328_18_gram223_checked : box30328_18_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram223_run box30328_18_gram223_left_eq box30328_18_gram223_right_eq box30328_18_gram224_checked box30328_18_gram247_checked

def box30328_18_gram285 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram286 box30328_18_gram295
private theorem box30328_18_gram285_checked : box30328_18_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram285_run box30328_18_gram285_left_eq box30328_18_gram285_right_eq box30328_18_gram286_checked box30328_18_gram295_checked

def box30328_18_gram313 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram314 box30328_18_gram321
private theorem box30328_18_gram313_checked : box30328_18_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram312_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram313_run box30328_18_gram313_left_eq box30328_18_gram313_right_eq box30328_18_gram314_checked box30328_18_gram321_checked

def box30328_18_gram312 : Tree 12 := .split 0 0x0 0 7 (92309950884086) box30328_18_gram313 box30328_18_gram328
private theorem box30328_18_gram312_checked : box30328_18_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram284_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram312_run box30328_18_gram312_left_eq box30328_18_gram312_right_eq box30328_18_gram313_checked box30328_18_gram328_checked

def box30328_18_gram284 : Tree 12 := .split 0 0x0 0 5 (184300009580316) box30328_18_gram285 box30328_18_gram312
private theorem box30328_18_gram284_checked : box30328_18_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram284_run box30328_18_gram284_left_eq box30328_18_gram284_right_eq box30328_18_gram285_checked box30328_18_gram312_checked

def box30328_18_gram266 : Tree 12 := .split 1 0xa073 5 7 (-164549377530908) box30328_18_gram267 box30328_18_gram284
private theorem box30328_18_gram266_checked : box30328_18_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram266_run box30328_18_gram266_left_eq box30328_18_gram266_right_eq box30328_18_gram267_checked box30328_18_gram284_checked

def box30328_18_gram222 : Tree 12 := .split 0 0x0 0 7 (69312436210029) box30328_18_gram223 box30328_18_gram266
private theorem box30328_18_gram222_checked : box30328_18_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram222_run box30328_18_gram222_left_eq box30328_18_gram222_right_eq box30328_18_gram223_checked box30328_18_gram266_checked

def box30328_18_gram112 : Tree 12 := .split 0 0x0 0 5 (161302494906259) box30328_18_gram113 box30328_18_gram222
private theorem box30328_18_gram112_checked : box30328_18_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram112_run box30328_18_gram112_left_eq box30328_18_gram112_right_eq box30328_18_gram113_checked box30328_18_gram222_checked

def box30328_18_gram111 : Tree 12 := .split 0 0x0 5 7 (-121801230807441) box30328_18_gram112 box30328_18_gram335
private theorem box30328_18_gram111_checked : box30328_18_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram110_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram111_run box30328_18_gram111_left_eq box30328_18_gram111_right_eq box30328_18_gram112_checked box30328_18_gram335_checked

def box30328_18_gram393 : Tree 12 := .split 1 0x65a7 0 5 (138304980232201) box30328_18_gram394 box30328_18_gram411
private theorem box30328_18_gram393_checked : box30328_18_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram373_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram393_run box30328_18_gram393_left_eq box30328_18_gram393_right_eq box30328_18_gram394_checked box30328_18_gram411_checked

def box30328_18_gram373 : Tree 12 := .split 1 0x8073 5 7 (-164549377530908) box30328_18_gram374 box30328_18_gram393
private theorem box30328_18_gram373_checked : box30328_18_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram373_run box30328_18_gram373_left_eq box30328_18_gram373_right_eq box30328_18_gram374_checked box30328_18_gram393_checked

def box30328_18_gram372 : Tree 12 := .split 0 0x0 0 7 (161302494906259) box30328_18_gram373 box30328_18_gram430
private theorem box30328_18_gram372_checked : box30328_18_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram371_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram372_run box30328_18_gram372_left_eq box30328_18_gram372_right_eq box30328_18_gram373_checked box30328_18_gram430_checked

def box30328_18_gram371 : Tree 12 := .split 6 0x72a6a67272a6a67272a6a672 0 5 (161302494906259) box30328_18_gram372 box30328_18_gram431
private theorem box30328_18_gram371_checked : box30328_18_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram370_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram371_run box30328_18_gram371_left_eq box30328_18_gram371_right_eq box30328_18_gram372_checked box30328_18_gram431_checked

def box30328_18_gram370 : Tree 12 := .split 4 0x72a6a073a6727230 5 7 (-121801230807441) box30328_18_gram371 box30328_18_gram444
private theorem box30328_18_gram370_checked : box30328_18_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram370_run box30328_18_gram370_left_eq box30328_18_gram370_right_eq box30328_18_gram371_checked box30328_18_gram444_checked

def box30328_18_gram110 : Tree 12 := .split 1 0x4051 0 7 (115307465558144) box30328_18_gram111 box30328_18_gram370
private theorem box30328_18_gram110_checked : box30328_18_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram110_run box30328_18_gram110_left_eq box30328_18_gram110_right_eq box30328_18_gram111_checked box30328_18_gram370_checked

def box30328_18_gram0 : Tree 12 := .split 4 0x729692a665a26320 0 5 (115307465558144) box30328_18_gram1 box30328_18_gram110
private theorem box30328_18_gram0_checked : box30328_18_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_start = true :=
  Tree.checkToFrom_split_eq box30328_18_gram0_run box30328_18_gram0_left_eq box30328_18_gram0_right_eq box30328_18_gram1_checked box30328_18_gram110_checked

def box30328_18 : CoherenceTree 12 := .box box30328_18_gram0

theorem box30328_18_checked : box30328_18.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (207112806300908, 207297524254374) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207297524254374)) (t := box30328_18_gram0)
    box30328_18_start_eq box30328_18_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
