module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram16
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram33
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram50
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram61
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram70
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram109
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram118
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram135
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram154
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram165
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram186
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram205
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram218
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram239
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram256
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram293
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram320
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram349
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram381
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram389
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram410
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram425
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram431
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram452
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram464
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram485
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram494
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram505
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.box36647_6_gram522

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_6_gram15 : Tree 11 := .split 3 0x21a6a2656152 5 6 (70029626330934) box36647_6_gram16 box36647_6_gram33
private theorem box36647_6_gram15_checked : box36647_6_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram15_run box36647_6_gram15_left_eq box36647_6_gram15_right_eq box36647_6_gram16_checked box36647_6_gram33_checked

def box36647_6_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (44590193718657) box36647_6_gram6 box36647_6_gram15
private theorem box36647_6_gram5_checked : box36647_6_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram5_run box36647_6_gram5_left_eq box36647_6_gram5_right_eq box36647_6_gram6_checked box36647_6_gram15_checked

def box36647_6_gram4 : Tree 11 := .split 1 0x4251 4 6 (-146347924167766) box36647_6_gram5 box36647_6_gram50
private theorem box36647_6_gram4_checked : box36647_6_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram4_run box36647_6_gram4_left_eq box36647_6_gram4_right_eq box36647_6_gram5_checked box36647_6_gram50_checked

def box36647_6_gram60 : Tree 11 := .split 0 0x0 5 6 (44590193718657) box36647_6_gram61 box36647_6_gram70
private theorem box36647_6_gram60_checked : box36647_6_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram60_run box36647_6_gram60_left_eq box36647_6_gram60_right_eq box36647_6_gram61_checked box36647_6_gram70_checked

def box36647_6_gram59 : Tree 11 := .split 0 0x0 4 6 (-146347924167766) box36647_6_gram60 box36647_6_gram109
private theorem box36647_6_gram59_checked : box36647_6_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram59_run box36647_6_gram59_left_eq box36647_6_gram59_right_eq box36647_6_gram60_checked box36647_6_gram109_checked

def box36647_6_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (44590193718657) box36647_6_gram4 box36647_6_gram59
private theorem box36647_6_gram3_checked : box36647_6_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram3_run box36647_6_gram3_left_eq box36647_6_gram3_right_eq box36647_6_gram4_checked box36647_6_gram59_checked

def box36647_6_gram117 : Tree 11 := .split 2 0xa4968694 5 6 (120908491555488) box36647_6_gram118 box36647_6_gram135
private theorem box36647_6_gram117_checked : box36647_6_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram116_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram117_run box36647_6_gram117_left_eq box36647_6_gram117_right_eq box36647_6_gram118_checked box36647_6_gram135_checked

def box36647_6_gram116 : Tree 11 := .split 1 0x9154 4 6 (-146347924167766) box36647_6_gram117 box36647_6_gram154
private theorem box36647_6_gram116_checked : box36647_6_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram115_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram116_run box36647_6_gram116_left_eq box36647_6_gram116_right_eq box36647_6_gram117_checked box36647_6_gram154_checked

def box36647_6_gram164 : Tree 11 := .split 1 0xa496 4 5 (70029626330934) box36647_6_gram165 box36647_6_gram186
private theorem box36647_6_gram164_checked : box36647_6_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram163_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram164_run box36647_6_gram164_left_eq box36647_6_gram164_right_eq box36647_6_gram165_checked box36647_6_gram186_checked

def box36647_6_gram163 : Tree 11 := .split 0 0x0 4 6 (-146347924167766) box36647_6_gram164 box36647_6_gram205
private theorem box36647_6_gram163_checked : box36647_6_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram115_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram163_run box36647_6_gram163_left_eq box36647_6_gram163_right_eq box36647_6_gram164_checked box36647_6_gram205_checked

def box36647_6_gram115 : Tree 11 := .split 3 0x615221a5a265 4 5 (44590193718657) box36647_6_gram116 box36647_6_gram163
private theorem box36647_6_gram115_checked : box36647_6_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram115_run box36647_6_gram115_left_eq box36647_6_gram115_right_eq box36647_6_gram116_checked box36647_6_gram163_checked

def box36647_6_gram217 : Tree 11 := .split 2 0x21a5a265 4 5 (19150761106380) box36647_6_gram218 box36647_6_gram239
private theorem box36647_6_gram217_checked : box36647_6_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram216_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram217_run box36647_6_gram217_left_eq box36647_6_gram217_right_eq box36647_6_gram218_checked box36647_6_gram239_checked

def box36647_6_gram216 : Tree 11 := .split 2 0xa4968694 5 6 (171787356780042) box36647_6_gram217 box36647_6_gram256
private theorem box36647_6_gram216_checked : box36647_6_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram215_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram216_run box36647_6_gram216_left_eq box36647_6_gram216_right_eq box36647_6_gram217_checked box36647_6_gram256_checked

def box36647_6_gram215 : Tree 11 := .split 0 0x0 4 6 (-146347924167766) box36647_6_gram216 box36647_6_gram293
private theorem box36647_6_gram215_checked : box36647_6_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram214_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram215_run box36647_6_gram215_left_eq box36647_6_gram215_right_eq box36647_6_gram216_checked box36647_6_gram293_checked

def box36647_6_gram214 : Tree 11 := .split 13 0x215050626052506260525062605295a69276a265506276526052 4 5 (44590193718657) box36647_6_gram215 box36647_6_gram320
private theorem box36647_6_gram214_checked : box36647_6_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram214_run box36647_6_gram214_left_eq box36647_6_gram214_right_eq box36647_6_gram215_checked box36647_6_gram320_checked

def box36647_6_gram114 : Tree 11 := .split 0 0x0 5 6 (146347924167765) box36647_6_gram115 box36647_6_gram214
private theorem box36647_6_gram114_checked : box36647_6_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram114_run box36647_6_gram114_left_eq box36647_6_gram114_right_eq box36647_6_gram115_checked box36647_6_gram214_checked

def box36647_6_gram2 : Tree 11 := .split 0 0x0 5 6 (95469058943211) box36647_6_gram3 box36647_6_gram114
private theorem box36647_6_gram2_checked : box36647_6_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram2_run box36647_6_gram2_left_eq box36647_6_gram2_right_eq box36647_6_gram3_checked box36647_6_gram114_checked

def box36647_6_gram1 : Tree 11 := .split 1 0x4251 4 6 (-95469058943212) box36647_6_gram2 box36647_6_gram349
private theorem box36647_6_gram1_checked : box36647_6_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram1_run box36647_6_gram1_left_eq box36647_6_gram1_right_eq box36647_6_gram2_checked box36647_6_gram349_checked

def box36647_6_gram388 : Tree 11 := .split 0 0x0 4 5 (120908491555488) box36647_6_gram389 box36647_6_gram410
private theorem box36647_6_gram388_checked : box36647_6_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram380_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram388_run box36647_6_gram388_left_eq box36647_6_gram388_right_eq box36647_6_gram389_checked box36647_6_gram410_checked

def box36647_6_gram380 : Tree 11 := .split 2 0xa4968694 5 6 (44590193718657) box36647_6_gram381 box36647_6_gram388
private theorem box36647_6_gram380_checked : box36647_6_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram379_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram380_run box36647_6_gram380_left_eq box36647_6_gram380_right_eq box36647_6_gram381_checked box36647_6_gram388_checked

def box36647_6_gram379 : Tree 11 := .split 1 0x9154 4 6 (-146347924167766) box36647_6_gram380 box36647_6_gram425
private theorem box36647_6_gram379_checked : box36647_6_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram378_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram379_run box36647_6_gram379_left_eq box36647_6_gram379_right_eq box36647_6_gram380_checked box36647_6_gram425_checked

def box36647_6_gram430 : Tree 11 := .split 7 0x215050419154a451405195415041 4 6 (-146347924167766) box36647_6_gram431 box36647_6_gram452
private theorem box36647_6_gram430_checked : box36647_6_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram378_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram430_run box36647_6_gram430_left_eq box36647_6_gram430_right_eq box36647_6_gram431_checked box36647_6_gram452_checked

def box36647_6_gram378 : Tree 11 := .split 1 0x61a5 4 5 (146347924167765) box36647_6_gram379 box36647_6_gram430
private theorem box36647_6_gram378_checked : box36647_6_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram377_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram378_run box36647_6_gram378_left_eq box36647_6_gram378_right_eq box36647_6_gram379_checked box36647_6_gram430_checked

def box36647_6_gram463 : Tree 11 := .split 3 0x615221a5a265 4 6 (-146347924167766) box36647_6_gram464 box36647_6_gram485
private theorem box36647_6_gram463_checked : box36647_6_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram462_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram463_run box36647_6_gram463_left_eq box36647_6_gram463_right_eq box36647_6_gram464_checked box36647_6_gram485_checked

def box36647_6_gram462 : Tree 11 := .split 0 0x0 5 6 (146347924167765) box36647_6_gram463 box36647_6_gram494
private theorem box36647_6_gram462_checked : box36647_6_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram461_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram462_run box36647_6_gram462_left_eq box36647_6_gram462_right_eq box36647_6_gram463_checked box36647_6_gram494_checked

def box36647_6_gram461 : Tree 11 := .split 2 0x92767652 4 5 (146347924167765) box36647_6_gram462 box36647_6_gram505
private theorem box36647_6_gram461_checked : box36647_6_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram377_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram461_run box36647_6_gram461_left_eq box36647_6_gram461_right_eq box36647_6_gram462_checked box36647_6_gram505_checked

def box36647_6_gram377 : Tree 11 := .split 0 0x0 5 6 (95469058943211) box36647_6_gram378 box36647_6_gram461
private theorem box36647_6_gram377_checked : box36647_6_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram376_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram377_run box36647_6_gram377_left_eq box36647_6_gram377_right_eq box36647_6_gram378_checked box36647_6_gram461_checked

def box36647_6_gram376 : Tree 11 := .split 1 0xa451 4 6 (-95469058943212) box36647_6_gram377 box36647_6_gram522
private theorem box36647_6_gram376_checked : box36647_6_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram376_run box36647_6_gram376_left_eq box36647_6_gram376_right_eq box36647_6_gram377_checked box36647_6_gram522_checked

def box36647_6_gram0 : Tree 11 := .split 1 0x3270 4 5 (95469058943211) box36647_6_gram1 box36647_6_gram376
private theorem box36647_6_gram0_checked : box36647_6_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_start = true :=
  Tree.checkToFrom_split_eq box36647_6_gram0_run box36647_6_gram0_left_eq box36647_6_gram0_right_eq box36647_6_gram1_checked box36647_6_gram376_checked

def box36647_6 : CoherenceTree 11 := .box box36647_6_gram0

theorem box36647_6_checked : box36647_6.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box36647_6_gram0)
    box36647_6_start_eq box36647_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
