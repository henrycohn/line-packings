module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram287
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram300
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram317
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram320
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram336
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram357
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram376
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram377
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram428
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram441
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.box19941_26_gram462

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_26_gram38 : Tree 12 := .split 2 0xb251b051 4 11 (50318914074800) box19941_26_gram39 box19941_26_gram52
private theorem box19941_26_gram38_checked : box19941_26_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram38_run box19941_26_gram38_left_eq box19941_26_gram38_right_eq box19941_26_gram39_checked box19941_26_gram52_checked

def box19941_26_gram70 : Tree 12 := .split 0 0x0 3 11 (-129547090978454) box19941_26_gram71 box19941_26_gram88
private theorem box19941_26_gram70_checked : box19941_26_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram70_run box19941_26_gram70_left_eq box19941_26_gram70_right_eq box19941_26_gram71_checked box19941_26_gram88_checked

def box19941_26_gram69 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram70 box19941_26_gram99
private theorem box19941_26_gram69_checked : box19941_26_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram37_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram69_run box19941_26_gram69_left_eq box19941_26_gram69_right_eq box19941_26_gram70_checked box19941_26_gram99_checked

def box19941_26_gram37 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram38 box19941_26_gram69
private theorem box19941_26_gram37_checked : box19941_26_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram7_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram37_run box19941_26_gram37_left_eq box19941_26_gram37_right_eq box19941_26_gram38_checked box19941_26_gram69_checked

def box19941_26_gram7 : Tree 12 := .split 1 0x4251 3 11 (-140865401964690) box19941_26_gram8 box19941_26_gram37
private theorem box19941_26_gram7_checked : box19941_26_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram6_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram7_run box19941_26_gram7_left_eq box19941_26_gram7_right_eq box19941_26_gram8_checked box19941_26_gram37_checked

def box19941_26_gram6 : Tree 12 := .split 0 0x0 4 11 (72955536047272) box19941_26_gram7 box19941_26_gram124
private theorem box19941_26_gram6_checked : box19941_26_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram6_run box19941_26_gram6_left_eq box19941_26_gram6_right_eq box19941_26_gram7_checked box19941_26_gram124_checked

def box19941_26_gram4 : Tree 12 := .split 0 0x0 3 11 (-163502023937162) box19941_26_gram5 box19941_26_gram6
private theorem box19941_26_gram4_checked : box19941_26_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram4_run box19941_26_gram4_left_eq box19941_26_gram4_right_eq box19941_26_gram5_checked box19941_26_gram6_checked

def box19941_26_gram153 : Tree 12 := .split 0 0x0 4 11 (72955536047272) box19941_26_gram154 box19941_26_gram181
private theorem box19941_26_gram153_checked : box19941_26_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram153_run box19941_26_gram153_left_eq box19941_26_gram153_right_eq box19941_26_gram154_checked box19941_26_gram181_checked

def box19941_26_gram3 : Tree 12 := .split 0 0x0 1 11 (72955536047272) box19941_26_gram4 box19941_26_gram153
private theorem box19941_26_gram3_checked : box19941_26_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram3_run box19941_26_gram3_left_eq box19941_26_gram3_right_eq box19941_26_gram4_checked box19941_26_gram153_checked

def box19941_26_gram2 : Tree 12 := .split 0 0x0 4 11 (118228779992217) box19941_26_gram3 box19941_26_gram192
private theorem box19941_26_gram2_checked : box19941_26_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram2_run box19941_26_gram2_left_eq box19941_26_gram2_right_eq box19941_26_gram3_checked box19941_26_gram192_checked

def box19941_26_gram286 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram287 box19941_26_gram300
private theorem box19941_26_gram286_checked : box19941_26_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram272_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram286_run box19941_26_gram286_left_eq box19941_26_gram286_right_eq box19941_26_gram287_checked box19941_26_gram300_checked

def box19941_26_gram272 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram273 box19941_26_gram286
private theorem box19941_26_gram272_checked : box19941_26_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram272_run box19941_26_gram272_left_eq box19941_26_gram272_right_eq box19941_26_gram273_checked box19941_26_gram286_checked

def box19941_26_gram271 : Tree 12 := .split 1 0xb051 3 11 (-95592158019745) box19941_26_gram272 box19941_26_gram317
private theorem box19941_26_gram271_checked : box19941_26_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram271_run box19941_26_gram271_left_eq box19941_26_gram271_right_eq box19941_26_gram272_checked box19941_26_gram317_checked

def box19941_26_gram270 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram271 box19941_26_gram320
private theorem box19941_26_gram270_checked : box19941_26_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram270_run box19941_26_gram270_left_eq box19941_26_gram270_right_eq box19941_26_gram271_checked box19941_26_gram320_checked

def box19941_26_gram335 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram336 box19941_26_gram357
private theorem box19941_26_gram335_checked : box19941_26_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram269_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram335_run box19941_26_gram335_left_eq box19941_26_gram335_right_eq box19941_26_gram336_checked box19941_26_gram357_checked

def box19941_26_gram269 : Tree 12 := .split 0 0x0 4 11 (72955536047272) box19941_26_gram270 box19941_26_gram335
private theorem box19941_26_gram269_checked : box19941_26_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram269_run box19941_26_gram269_left_eq box19941_26_gram269_right_eq box19941_26_gram270_checked box19941_26_gram335_checked

def box19941_26_gram268 : Tree 12 := .split 2 0x4251b251 3 11 (-72955536047273) box19941_26_gram269 box19941_26_gram376
private theorem box19941_26_gram268_checked : box19941_26_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram268_run box19941_26_gram268_left_eq box19941_26_gram268_right_eq box19941_26_gram269_checked box19941_26_gram376_checked

def box19941_26_gram210 : Tree 12 := .split 0 0x0 1 11 (72955536047272) box19941_26_gram211 box19941_26_gram268
private theorem box19941_26_gram210_checked : box19941_26_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram210_run box19941_26_gram210_left_eq box19941_26_gram210_right_eq box19941_26_gram211_checked box19941_26_gram268_checked

def box19941_26_gram209 : Tree 12 := .split 0 0x0 4 11 (118228779992217) box19941_26_gram210 box19941_26_gram377
private theorem box19941_26_gram209_checked : box19941_26_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram209_run box19941_26_gram209_left_eq box19941_26_gram209_right_eq box19941_26_gram210_checked box19941_26_gram377_checked

def box19941_26_gram1 : Tree 12 := .split 27 0x657161206153605260325021823021306320321021532130321021532130321021532130321021536052502121303210215321303210 3 11 (-118228779992217) box19941_26_gram2 box19941_26_gram209
private theorem box19941_26_gram1_checked : box19941_26_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram1_run box19941_26_gram1_left_eq box19941_26_gram1_right_eq box19941_26_gram2_checked box19941_26_gram209_checked

def box19941_26_gram427 : Tree 12 := .split 0 0x0 3 11 (-79754672605009) box19941_26_gram428 box19941_26_gram441
private theorem box19941_26_gram427_checked : box19941_26_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram426_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram427_run box19941_26_gram427_left_eq box19941_26_gram427_right_eq box19941_26_gram428_checked box19941_26_gram441_checked

def box19941_26_gram426 : Tree 12 := .split 29 0x6571612042107253615360526032b251b05150218230213063203210215360525021213032102153213032102153213032102153213032102153 4 11 (118228779992217) box19941_26_gram427 box19941_26_gram462
private theorem box19941_26_gram426_checked : box19941_26_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram426_run box19941_26_gram426_left_eq box19941_26_gram426_right_eq box19941_26_gram427_checked box19941_26_gram462_checked

def box19941_26_gram0 : Tree 12 := .split 17 0x21303210215321303210215321303210215321303210215343713251753121303210 1 11 (118228779992217) box19941_26_gram1 box19941_26_gram426
private theorem box19941_26_gram0_checked : box19941_26_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_start = true :=
  Tree.checkToFrom_split_eq box19941_26_gram0_run box19941_26_gram0_left_eq box19941_26_gram0_right_eq box19941_26_gram1_checked box19941_26_gram426_checked

def box19941_26 : CoherenceTree 12 := .box box19941_26_gram0

theorem box19941_26_checked : box19941_26.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (208590549928640, 208775267882106) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208775267882106)) (t := box19941_26_gram0)
    box19941_26_start_eq box19941_26_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
