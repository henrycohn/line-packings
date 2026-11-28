module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram242
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram291
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram313
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram324
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram333
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram337
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram359
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram364
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram410
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram425
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram432
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram437
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram483
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.box19941_29_gram518

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_29_gram38 : Tree 12 := .split 0 0x0 3 11 (-130578416770590) box19941_29_gram39 box19941_29_gram52
private theorem box19941_29_gram38_checked : box19941_29_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram38_run box19941_29_gram38_left_eq box19941_29_gram38_right_eq box19941_29_gram39_checked box19941_29_gram52_checked

def box19941_29_gram18 : Tree 12 := .split 2 0xb052b251 4 11 (51827411798673) box19941_29_gram19 box19941_29_gram38
private theorem box19941_29_gram18_checked : box19941_29_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram18_run box19941_29_gram18_left_eq box19941_29_gram18_right_eq box19941_29_gram19_checked box19941_29_gram38_checked

def box19941_29_gram64 : Tree 12 := .split 0 0x0 3 11 (-130578416770590) box19941_29_gram65 box19941_29_gram82
private theorem box19941_29_gram64_checked : box19941_29_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram64_run box19941_29_gram64_left_eq box19941_29_gram64_right_eq box19941_29_gram65_checked box19941_29_gram82_checked

def box19941_29_gram101 : Tree 12 := .split 0 0x0 3 11 (-130578416770590) box19941_29_gram102 box19941_29_gram111
private theorem box19941_29_gram101_checked : box19941_29_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram101_run box19941_29_gram101_left_eq box19941_29_gram101_right_eq box19941_29_gram102_checked box19941_29_gram111_checked

def box19941_29_gram63 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram64 box19941_29_gram101
private theorem box19941_29_gram63_checked : box19941_29_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram63_run box19941_29_gram63_left_eq box19941_29_gram63_right_eq box19941_29_gram64_checked box19941_29_gram101_checked

def box19941_29_gram17 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram18 box19941_29_gram63
private theorem box19941_29_gram17_checked : box19941_29_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram17_run box19941_29_gram17_left_eq box19941_29_gram17_right_eq box19941_29_gram18_checked box19941_29_gram63_checked

def box19941_29_gram7 : Tree 12 := .split 1 0x4251 3 11 (-141828560338007) box19941_29_gram8 box19941_29_gram17
private theorem box19941_29_gram7_checked : box19941_29_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram7_run box19941_29_gram7_left_eq box19941_29_gram7_right_eq box19941_29_gram8_checked box19941_29_gram17_checked

def box19941_29_gram6 : Tree 12 := .split 0 0x0 4 11 (74327698933506) box19941_29_gram7 box19941_29_gram134
private theorem box19941_29_gram6_checked : box19941_29_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram6_run box19941_29_gram6_left_eq box19941_29_gram6_right_eq box19941_29_gram7_checked box19941_29_gram134_checked

def box19941_29_gram4 : Tree 12 := .split 0 0x0 3 11 (-164328847472840) box19941_29_gram5 box19941_29_gram6
private theorem box19941_29_gram4_checked : box19941_29_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram4_run box19941_29_gram4_left_eq box19941_29_gram4_right_eq box19941_29_gram5_checked box19941_29_gram6_checked

def box19941_29_gram3 : Tree 12 := .split 0 0x0 1 11 (74327698933506) box19941_29_gram4 box19941_29_gram161
private theorem box19941_29_gram3_checked : box19941_29_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram3_run box19941_29_gram3_left_eq box19941_29_gram3_right_eq box19941_29_gram4_checked box19941_29_gram161_checked

def box19941_29_gram2 : Tree 12 := .split 0 0x0 4 11 (119328273203173) box19941_29_gram3 box19941_29_gram190
private theorem box19941_29_gram2_checked : box19941_29_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram2_run box19941_29_gram2_left_eq box19941_29_gram2_right_eq box19941_29_gram3_checked box19941_29_gram190_checked

def box19941_29_gram210 : Tree 12 := .split 0 0x0 4 11 (74327698933506) box19941_29_gram211 box19941_29_gram242
private theorem box19941_29_gram210_checked : box19941_29_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram210_run box19941_29_gram210_left_eq box19941_29_gram210_right_eq box19941_29_gram211_checked box19941_29_gram242_checked

def box19941_29_gram209 : Tree 12 := .split 0 0x0 3 11 (-74327698933507) box19941_29_gram210 box19941_29_gram291
private theorem box19941_29_gram209_checked : box19941_29_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram209_run box19941_29_gram209_left_eq box19941_29_gram209_right_eq box19941_29_gram210_checked box19941_29_gram291_checked

def box19941_29_gram312 : Tree 12 := .split 11 0x657161206153605250b16571b073708187b381b3b731 4 11 (63077555366089) box19941_29_gram313 box19941_29_gram324
private theorem box19941_29_gram312_checked : box19941_29_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram311_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram312_run box19941_29_gram312_left_eq box19941_29_gram312_right_eq box19941_29_gram313_checked box19941_29_gram324_checked

def box19941_29_gram311 : Tree 12 := .split 0 0x0 3 11 (-108078129635757) box19941_29_gram312 box19941_29_gram333
private theorem box19941_29_gram311_checked : box19941_29_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram310_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram311_run box19941_29_gram311_left_eq box19941_29_gram311_right_eq box19941_29_gram312_checked box19941_29_gram333_checked

def box19941_29_gram336 : Tree 12 := .split 7 0xa2b5a5b495a454b1b251b051b731 3 11 (-108078129635757) box19941_29_gram337 box19941_29_gram348
private theorem box19941_29_gram336_checked : box19941_29_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram310_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram336_run box19941_29_gram336_left_eq box19941_29_gram336_right_eq box19941_29_gram337_checked box19941_29_gram348_checked

def box19941_29_gram310 : Tree 12 := .split 0 0x0 1 11 (85577842500922) box19941_29_gram311 box19941_29_gram336
private theorem box19941_29_gram310_checked : box19941_29_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram310_run box19941_29_gram310_left_eq box19941_29_gram310_right_eq box19941_29_gram311_checked box19941_29_gram336_checked

def box19941_29_gram296 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram297 box19941_29_gram310
private theorem box19941_29_gram296_checked : box19941_29_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram295_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram296_run box19941_29_gram296_left_eq box19941_29_gram296_right_eq box19941_29_gram297_checked box19941_29_gram310_checked

def box19941_29_gram295 : Tree 12 := .split 1 0xb051 3 11 (-96827986068340) box19941_29_gram296 box19941_29_gram359
private theorem box19941_29_gram295_checked : box19941_29_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram294_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram295_run box19941_29_gram295_left_eq box19941_29_gram295_right_eq box19941_29_gram296_checked box19941_29_gram359_checked

def box19941_29_gram294 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram295 box19941_29_gram364
private theorem box19941_29_gram294_checked : box19941_29_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram293_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram294_run box19941_29_gram294_left_eq box19941_29_gram294_right_eq box19941_29_gram295_checked box19941_29_gram364_checked

def box19941_29_gram409 : Tree 12 := .split 2 0xb251b051 4 11 (96827986068339) box19941_29_gram410 box19941_29_gram425
private theorem box19941_29_gram409_checked : box19941_29_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram379_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram409_run box19941_29_gram409_left_eq box19941_29_gram409_right_eq box19941_29_gram410_checked box19941_29_gram425_checked

def box19941_29_gram379 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram380 box19941_29_gram409
private theorem box19941_29_gram379_checked : box19941_29_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram293_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram379_run box19941_29_gram379_left_eq box19941_29_gram379_right_eq box19941_29_gram380_checked box19941_29_gram409_checked

def box19941_29_gram293 : Tree 12 := .split 0 0x0 4 11 (74327698933506) box19941_29_gram294 box19941_29_gram379
private theorem box19941_29_gram293_checked : box19941_29_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram292_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram293_run box19941_29_gram293_left_eq box19941_29_gram293_right_eq box19941_29_gram294_checked box19941_29_gram379_checked

def box19941_29_gram292 : Tree 12 := .split 1 0xb051 3 11 (-74327698933507) box19941_29_gram293 box19941_29_gram432
private theorem box19941_29_gram292_checked : box19941_29_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram292_run box19941_29_gram292_left_eq box19941_29_gram292_right_eq box19941_29_gram293_checked box19941_29_gram432_checked

def box19941_29_gram208 : Tree 12 := .split 0 0x0 1 11 (74327698933506) box19941_29_gram209 box19941_29_gram292
private theorem box19941_29_gram208_checked : box19941_29_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram208_run box19941_29_gram208_left_eq box19941_29_gram208_right_eq box19941_29_gram209_checked box19941_29_gram292_checked

def box19941_29_gram207 : Tree 12 := .split 0 0x0 4 11 (119328273203173) box19941_29_gram208 box19941_29_gram437
private theorem box19941_29_gram207_checked : box19941_29_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram207_run box19941_29_gram207_left_eq box19941_29_gram207_right_eq box19941_29_gram208_checked box19941_29_gram437_checked

def box19941_29_gram1 : Tree 12 := .split 23 0x63206120605260325021823021303210215321303210215321303210215321303210215321303210215321303210 3 11 (-119328273203173) box19941_29_gram2 box19941_29_gram207
private theorem box19941_29_gram1_checked : box19941_29_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram1_run box19941_29_gram1_left_eq box19941_29_gram1_right_eq box19941_29_gram2_checked box19941_29_gram207_checked

def box19941_29_gram482 : Tree 12 := .split 30 0x6571612042103210725361532153605260325021823021306320321021536052213032102153213032102153213032102153b351b251502121303210 4 11 (119328273203173) box19941_29_gram483 box19941_29_gram518
private theorem box19941_29_gram482_checked : box19941_29_gram482.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram482_run box19941_29_gram482_left_eq box19941_29_gram482_right_eq box19941_29_gram483_checked box19941_29_gram518_checked

def box19941_29_gram0 : Tree 12 := .split 14 0x21303210215332102153213032102153213032102153b65243717531 1 11 (119328273203173) box19941_29_gram1 box19941_29_gram482
private theorem box19941_29_gram0_checked : box19941_29_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_start = true :=
  Tree.checkToFrom_split_eq box19941_29_gram0_run box19941_29_gram0_left_eq box19941_29_gram0_right_eq box19941_29_gram1_checked box19941_29_gram482_checked

def box19941_29 : CoherenceTree 12 := .box box19941_29_gram0

theorem box19941_29_checked : box19941_29.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (209144703789039, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (209144703789039, 209329421742506)) (t := box19941_29_gram0)
    box19941_29_start_eq box19941_29_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
