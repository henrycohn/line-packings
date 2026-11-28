module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram148_right.bind (run row18909Orientation.signs 2 0x92539532))).map Grid.toRows)
private def box18909_0_gram164_run0 : Option (Grid 12) := box18909_0_gram164_run0Rows.map Grid.ofRows
private theorem box18909_0_gram164_run0_eq : (box18909_0_gram148_right.bind (run row18909Orientation.signs 2 0x92539532)) = box18909_0_gram164_run0 := by decide +kernel

private theorem box18909_0_gram164_run : box18909_0_gram148_right.bind (run row18909Orientation.signs 2 0x92539532) = box18909_0_gram164_run0 :=
  box18909_0_gram164_run0_eq

private def box18909_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram164_run0 0 0 5 9 (163054513363758) false).map Grid.toRows)
private def box18909_0_gram164_left : Option (Grid 12) := box18909_0_gram164_leftRows.map Grid.ofRows
private theorem box18909_0_gram164_left_eq : splitChild? row18909Orientation.signs box18909_0_gram164_run0 0 0 5 9 (163054513363758) false = box18909_0_gram164_left := by decide +kernel

private def box18909_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram164_run0 0 0 5 9 (163054513363758) true).map Grid.toRows)
private def box18909_0_gram164_right : Option (Grid 12) := box18909_0_gram164_rightRows.map Grid.ofRows
private theorem box18909_0_gram164_right_eq : splitChild? row18909Orientation.signs box18909_0_gram164_run0 0 0 5 9 (163054513363758) true = box18909_0_gram164_right := by decide +kernel

private theorem box18909_0_gram165_run : box18909_0_gram164_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram164_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram164_left

private def box18909_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram164_left 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram165_left : Option (Grid 12) := box18909_0_gram165_leftRows.map Grid.ofRows
private theorem box18909_0_gram165_left_eq : splitChild? row18909Orientation.signs box18909_0_gram164_left 0 0 1 9 (108831982392899) false = box18909_0_gram165_left := by decide +kernel

private def box18909_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram164_left 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram165_right : Option (Grid 12) := box18909_0_gram165_rightRows.map Grid.ofRows
private theorem box18909_0_gram165_right_eq : splitChild? row18909Orientation.signs box18909_0_gram164_left 0 0 1 9 (108831982392899) true = box18909_0_gram165_right := by decide +kernel

private def box18909_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram165_left.bind (run row18909Orientation.signs 32 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a95121303210a195219392534392213032104296219392534291a971a95190519231502121303210a1952193925372532130321021939253923142312130321021937591))).map Grid.toRows)
private def box18909_0_gram166_run0 : Option (Grid 12) := box18909_0_gram166_run0Rows.map Grid.ofRows
private theorem box18909_0_gram166_run0_eq : (box18909_0_gram165_left.bind (run row18909Orientation.signs 32 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a95121303210a195219392534392213032104296219392534291a971a95190519231502121303210a1952193925372532130321021939253923142312130321021937591)) = box18909_0_gram166_run0 := by decide +kernel

private def box18909_0_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram166_run0.bind (run row18909Orientation.signs 22 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a9512130))).map Grid.toRows)
private def box18909_0_gram166_run32 : Option (Grid 12) := box18909_0_gram166_run32Rows.map Grid.ofRows
private theorem box18909_0_gram166_run32_eq : (box18909_0_gram166_run0.bind (run row18909Orientation.signs 22 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a9512130)) = box18909_0_gram166_run32 := by decide +kernel

private theorem box18909_0_gram166_run : box18909_0_gram165_left.bind (run row18909Orientation.signs 54 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a95121303210a195219392534392213032104296219392534291a971a95190519231502121303210a1952193925372532130321021939253923142312130321021937591) = box18909_0_gram166_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a95121303210a195219392534392213032104296219392534291a971a95190519231502121303210a1952193925372532130321021939253923142312130321021937591 box18909_0_gram166_run0_eq (box18909_0_gram166_run32_eq)

private def box18909_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram166_run32 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram166_left : Option (Grid 12) := box18909_0_gram166_leftRows.map Grid.ofRows
private theorem box18909_0_gram166_left_eq : splitChild? row18909Orientation.signs box18909_0_gram166_run32 0 0 3 9 (-37428308195352) false = box18909_0_gram166_left := by decide +kernel

private def box18909_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram166_run32 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram166_right : Option (Grid 12) := box18909_0_gram166_rightRows.map Grid.ofRows
private theorem box18909_0_gram166_right_eq : splitChild? row18909Orientation.signs box18909_0_gram166_run32 0 0 3 9 (-37428308195352) true = box18909_0_gram166_right := by decide +kernel

private def box18909_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram166_left.bind (run row18909Orientation.signs 32 0x429692536471643192314231639021303210619476926492639261526052653272a174916391a27192314231502163902130321042966194729371932193925364924391729192314231903121303210))).map Grid.toRows)
private def box18909_0_gram167_run0 : Option (Grid 12) := box18909_0_gram167_run0Rows.map Grid.ofRows
private theorem box18909_0_gram167_run0_eq : (box18909_0_gram166_left.bind (run row18909Orientation.signs 32 0x429692536471643192314231639021303210619476926492639261526052653272a174916391a27192314231502163902130321042966194729371932193925364924391729192314231903121303210)) = box18909_0_gram167_run0 := by decide +kernel

private def box18909_0_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram167_run0.bind (run row18909Orientation.signs 8 0x42969253647164319231423163902130))).map Grid.toRows)
private def box18909_0_gram167_run32 : Option (Grid 12) := box18909_0_gram167_run32Rows.map Grid.ofRows
private theorem box18909_0_gram167_run32_eq : (box18909_0_gram167_run0.bind (run row18909Orientation.signs 8 0x42969253647164319231423163902130)) = box18909_0_gram167_run32 := by decide +kernel

private theorem box18909_0_gram167_run : box18909_0_gram166_left.bind (run row18909Orientation.signs 40 0x429692536471643192314231639021303210619476926492639261526052653272a174916391a27192314231502163902130321042966194729371932193925364924391729192314231903121303210) = box18909_0_gram167_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x429692536471643192314231639021303210619476926492639261526052653272a174916391a27192314231502163902130321042966194729371932193925364924391729192314231903121303210 box18909_0_gram167_run0_eq (box18909_0_gram167_run32_eq)

def box18909_0_gram167 : Tree 12 := .close 40 0x429692536471643192314231639021303210619476926492639261526052653272a174916391a27192314231502163902130321042966194729371932193925364924391729192314231903121303210
private theorem box18909_0_gram167_checked : box18909_0_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram167_run (by decide +kernel)

private def box18909_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram166_right.bind (run row18909Orientation.signs 7 0x2196619464936193639292316390))).map Grid.toRows)
private def box18909_0_gram168_run0 : Option (Grid 12) := box18909_0_gram168_run0Rows.map Grid.ofRows
private theorem box18909_0_gram168_run0_eq : (box18909_0_gram166_right.bind (run row18909Orientation.signs 7 0x2196619464936193639292316390)) = box18909_0_gram168_run0 := by decide +kernel

private theorem box18909_0_gram168_run : box18909_0_gram166_right.bind (run row18909Orientation.signs 7 0x2196619464936193639292316390) = box18909_0_gram168_run0 :=
  box18909_0_gram168_run0_eq

def box18909_0_gram168 : Tree 12 := .close 7 0x2196619464936193639292316390
private theorem box18909_0_gram168_checked : box18909_0_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram168_run (by decide +kernel)

def box18909_0_gram166 : Tree 12 := .split 54 0x42962193925364929231423121303210219392536052213032104296a1956593219392534391a971a95121303210a195219392534392213032104296219392534291a971a95190519231502121303210a1952193925372532130321021939253923142312130321021937591 3 9 (-37428308195352) box18909_0_gram167 box18909_0_gram168
private theorem box18909_0_gram166_checked : box18909_0_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram166_run box18909_0_gram166_left_eq box18909_0_gram166_right_eq box18909_0_gram167_checked box18909_0_gram168_checked

private def box18909_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram165_right.bind (run row18909Orientation.signs 13 0x9174749143519174749154919174749143717194917474919051))).map Grid.toRows)
private def box18909_0_gram169_run0 : Option (Grid 12) := box18909_0_gram169_run0Rows.map Grid.ofRows
private theorem box18909_0_gram169_run0_eq : (box18909_0_gram165_right.bind (run row18909Orientation.signs 13 0x9174749143519174749154919174749143717194917474919051)) = box18909_0_gram169_run0 := by decide +kernel

private theorem box18909_0_gram169_run : box18909_0_gram165_right.bind (run row18909Orientation.signs 13 0x9174749143519174749154919174749143717194917474919051) = box18909_0_gram169_run0 :=
  box18909_0_gram169_run0_eq

private def box18909_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram169_run0 0 0 3 9 (-37428308195352) false).map Grid.toRows)
private def box18909_0_gram169_left : Option (Grid 12) := box18909_0_gram169_leftRows.map Grid.ofRows
private theorem box18909_0_gram169_left_eq : splitChild? row18909Orientation.signs box18909_0_gram169_run0 0 0 3 9 (-37428308195352) false = box18909_0_gram169_left := by decide +kernel

private def box18909_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram169_run0 0 0 3 9 (-37428308195352) true).map Grid.toRows)
private def box18909_0_gram169_right : Option (Grid 12) := box18909_0_gram169_rightRows.map Grid.ofRows
private theorem box18909_0_gram169_right_eq : splitChild? row18909Orientation.signs box18909_0_gram169_run0 0 0 3 9 (-37428308195352) true = box18909_0_gram169_right := by decide +kernel

private def box18909_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram169_left.bind (run row18909Orientation.signs 2 0x65937293))).map Grid.toRows)
private def box18909_0_gram170_run0 : Option (Grid 12) := box18909_0_gram170_run0Rows.map Grid.ofRows
private theorem box18909_0_gram170_run0_eq : (box18909_0_gram169_left.bind (run row18909Orientation.signs 2 0x65937293)) = box18909_0_gram170_run0 := by decide +kernel

private theorem box18909_0_gram170_run : box18909_0_gram169_left.bind (run row18909Orientation.signs 2 0x65937293) = box18909_0_gram170_run0 :=
  box18909_0_gram170_run0_eq

private def box18909_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram170_run0 0 0 5 9 (144263862708803) false).map Grid.toRows)
private def box18909_0_gram170_left : Option (Grid 12) := box18909_0_gram170_leftRows.map Grid.ofRows
private theorem box18909_0_gram170_left_eq : splitChild? row18909Orientation.signs box18909_0_gram170_run0 0 0 5 9 (144263862708803) false = box18909_0_gram170_left := by decide +kernel

private def box18909_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram170_run0 0 0 5 9 (144263862708803) true).map Grid.toRows)
private def box18909_0_gram170_right : Option (Grid 12) := box18909_0_gram170_rightRows.map Grid.ofRows
private theorem box18909_0_gram170_right_eq : splitChild? row18909Orientation.signs box18909_0_gram170_run0 0 0 5 9 (144263862708803) true = box18909_0_gram170_right := by decide +kernel

private def box18909_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram170_left.bind (run row18909Orientation.signs 5 0x65326390639592539051))).map Grid.toRows)
private def box18909_0_gram171_run0 : Option (Grid 12) := box18909_0_gram171_run0Rows.map Grid.ofRows
private theorem box18909_0_gram171_run0_eq : (box18909_0_gram170_left.bind (run row18909Orientation.signs 5 0x65326390639592539051)) = box18909_0_gram171_run0 := by decide +kernel

private theorem box18909_0_gram171_run : box18909_0_gram170_left.bind (run row18909Orientation.signs 5 0x65326390639592539051) = box18909_0_gram171_run0 :=
  box18909_0_gram171_run0_eq

private def box18909_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram171_run0 0 0 1 9 (122231588329511) false).map Grid.toRows)
private def box18909_0_gram171_left : Option (Grid 12) := box18909_0_gram171_leftRows.map Grid.ofRows
private theorem box18909_0_gram171_left_eq : splitChild? row18909Orientation.signs box18909_0_gram171_run0 0 0 1 9 (122231588329511) false = box18909_0_gram171_left := by decide +kernel

private def box18909_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram171_run0 0 0 1 9 (122231588329511) true).map Grid.toRows)
private def box18909_0_gram171_right : Option (Grid 12) := box18909_0_gram171_rightRows.map Grid.ofRows
private theorem box18909_0_gram171_right_eq : splitChild? row18909Orientation.signs box18909_0_gram171_run0 0 0 1 9 (122231588329511) true = box18909_0_gram171_right := by decide +kernel

private def box18909_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram171_left.bind (run row18909Orientation.signs 21 0x324121303210429621966194219464539253615265326391423163903290429661946453549143919031))).map Grid.toRows)
private def box18909_0_gram172_run0 : Option (Grid 12) := box18909_0_gram172_run0Rows.map Grid.ofRows
private theorem box18909_0_gram172_run0_eq : (box18909_0_gram171_left.bind (run row18909Orientation.signs 21 0x324121303210429621966194219464539253615265326391423163903290429661946453549143919031)) = box18909_0_gram172_run0 := by decide +kernel

private theorem box18909_0_gram172_run : box18909_0_gram171_left.bind (run row18909Orientation.signs 21 0x324121303210429621966194219464539253615265326391423163903290429661946453549143919031) = box18909_0_gram172_run0 :=
  box18909_0_gram172_run0_eq

def box18909_0_gram172 : Tree 12 := .close 21 0x324121303210429621966194219464539253615265326391423163903290429661946453549143919031
private theorem box18909_0_gram172_checked : box18909_0_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram172_run (by decide +kernel)

private def box18909_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram171_right.bind (run row18909Orientation.signs 17 0x54212130542032104296219464535042653263914231403142966194645354914391))).map Grid.toRows)
private def box18909_0_gram173_run0 : Option (Grid 12) := box18909_0_gram173_run0Rows.map Grid.ofRows
private theorem box18909_0_gram173_run0_eq : (box18909_0_gram171_right.bind (run row18909Orientation.signs 17 0x54212130542032104296219464535042653263914231403142966194645354914391)) = box18909_0_gram173_run0 := by decide +kernel

private theorem box18909_0_gram173_run : box18909_0_gram171_right.bind (run row18909Orientation.signs 17 0x54212130542032104296219464535042653263914231403142966194645354914391) = box18909_0_gram173_run0 :=
  box18909_0_gram173_run0_eq

def box18909_0_gram173 : Tree 12 := .close 17 0x54212130542032104296219464535042653263914231403142966194645354914391
private theorem box18909_0_gram173_checked : box18909_0_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram171_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram173_run (by decide +kernel)

def box18909_0_gram171 : Tree 12 := .split 5 0x65326390639592539051 1 9 (122231588329511) box18909_0_gram172 box18909_0_gram173
private theorem box18909_0_gram171_checked : box18909_0_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram171_run box18909_0_gram171_left_eq box18909_0_gram171_right_eq box18909_0_gram172_checked box18909_0_gram173_checked

private def box18909_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram170_right.bind (run row18909Orientation.signs 32 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253a971a9513210a3974296a195a0939253a052a491a971a951905121303210a397a395a19521944291a971a471a2714271a951725142966395a195759392537591))).map Grid.toRows)
private def box18909_0_gram174_run0 : Option (Grid 12) := box18909_0_gram174_run0Rows.map Grid.ofRows
private theorem box18909_0_gram174_run0_eq : (box18909_0_gram170_right.bind (run row18909Orientation.signs 32 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253a971a9513210a3974296a195a0939253a052a491a971a951905121303210a397a395a19521944291a971a471a2714271a951725142966395a195759392537591)) = box18909_0_gram174_run0 := by decide +kernel

private def box18909_0_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram174_run0.bind (run row18909Orientation.signs 20 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253))).map Grid.toRows)
private def box18909_0_gram174_run32 : Option (Grid 12) := box18909_0_gram174_run32Rows.map Grid.ofRows
private theorem box18909_0_gram174_run32_eq : (box18909_0_gram174_run0.bind (run row18909Orientation.signs 20 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253)) = box18909_0_gram174_run32 := by decide +kernel

private theorem box18909_0_gram174_run : box18909_0_gram170_right.bind (run row18909Orientation.signs 52 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253a971a9513210a3974296a195a0939253a052a491a971a951905121303210a397a395a19521944291a971a471a2714271a951725142966395a195759392537591) = box18909_0_gram174_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253a971a9513210a3974296a195a0939253a052a491a971a951905121303210a397a395a19521944291a971a471a2714271a951725142966395a195759392537591 box18909_0_gram174_run0_eq (box18909_0_gram174_run32_eq)

private def box18909_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram174_run32 0 0 1 9 (122231588329511) false).map Grid.toRows)
private def box18909_0_gram174_left : Option (Grid 12) := box18909_0_gram174_leftRows.map Grid.ofRows
private theorem box18909_0_gram174_left_eq : splitChild? row18909Orientation.signs box18909_0_gram174_run32 0 0 1 9 (122231588329511) false = box18909_0_gram174_left := by decide +kernel

private def box18909_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram174_run32 0 0 1 9 (122231588329511) true).map Grid.toRows)
private def box18909_0_gram174_right : Option (Grid 12) := box18909_0_gram174_rightRows.map Grid.ofRows
private theorem box18909_0_gram174_right_eq : splitChild? row18909Orientation.signs box18909_0_gram174_run32 0 0 1 9 (122231588329511) true = box18909_0_gram174_right := by decide +kernel

private def box18909_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram174_left.bind (run row18909Orientation.signs 32 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290a480a8402130321064a9a397a195619472932193a093925364926092a05272a1a4915491a3914391a29172914291a971a951905190315021a480a84021303210))).map Grid.toRows)
private def box18909_0_gram175_run0 : Option (Grid 12) := box18909_0_gram175_run0Rows.map Grid.ofRows
private theorem box18909_0_gram175_run0_eq : (box18909_0_gram174_left.bind (run row18909Orientation.signs 32 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290a480a8402130321064a9a397a195619472932193a093925364926092a05272a1a4915491a3914391a29172914291a971a951905190315021a480a84021303210)) = box18909_0_gram175_run0 := by decide +kernel

private def box18909_0_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram175_run0.bind (run row18909Orientation.signs 32 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290))).map Grid.toRows)
private def box18909_0_gram175_run32 : Option (Grid 12) := box18909_0_gram175_run32Rows.map Grid.ofRows
private theorem box18909_0_gram175_run32_eq : (box18909_0_gram175_run0.bind (run row18909Orientation.signs 32 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290)) = box18909_0_gram175_run32 := by decide +kernel

private def box18909_0_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram175_run32.bind (run row18909Orientation.signs 17 0x907390637053536250626052653275a163a160a1a691a97193415341a031a6215021))).map Grid.toRows)
private def box18909_0_gram175_run64 : Option (Grid 12) := box18909_0_gram175_run64Rows.map Grid.ofRows
private theorem box18909_0_gram175_run64_eq : (box18909_0_gram175_run32.bind (run row18909Orientation.signs 17 0x907390637053536250626052653275a163a160a1a691a97193415341a031a6215021)) = box18909_0_gram175_run64 := by decide +kernel

private theorem box18909_0_gram175_run : box18909_0_gram174_left.bind (run row18909Orientation.signs 81 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290a480a8402130321064a9a397a195619472932193a093925364926092a05272a1a4915491a3914391a29172914291a971a951905190315021a480a84021303210) = box18909_0_gram175_run64 :=
  run_from_eq row18909Orientation.signs 32 49 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290a480a8402130321064a9a397a195619472932193a093925364926092a05272a1a4915491a3914391a29172914291a971a951905190315021a480a84021303210 box18909_0_gram175_run0_eq (run_from_eq row18909Orientation.signs 32 17 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290 box18909_0_gram175_run32_eq (box18909_0_gram175_run64_eq))

def box18909_0_gram175 : Tree 12 := .close 81 0x907390637053536250626052653275a163a160a1a691a97193415341a031a621502163903290213043a8a39792a5a195619460942193709392536152a0526052653264a143a190a1a691a4916391a971a271a951a3415341a0314031502163903290a480a8402130321064a9a397a195619472932193a093925364926092a05272a1a4915491a3914391a29172914291a971a951905190315021a480a84021303210
private theorem box18909_0_gram175_checked : box18909_0_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram174_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram175_run (by decide +kernel)

private def box18909_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram174_right.bind (run row18909Orientation.signs 32 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691a4917491a9716471a951905140315021a480a840213072103210a1957194619421949174a093709364536152653276a1749154914391a9519031639021303210))).map Grid.toRows)
private def box18909_0_gram176_run0 : Option (Grid 12) := box18909_0_gram176_run0Rows.map Grid.ofRows
private theorem box18909_0_gram176_run0_eq : (box18909_0_gram174_right.bind (run row18909Orientation.signs 32 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691a4917491a9716471a951905140315021a480a840213072103210a1957194619421949174a093709364536152653276a1749154914391a9519031639021303210)) = box18909_0_gram176_run0 := by decide +kernel

private def box18909_0_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram176_run0.bind (run row18909Orientation.signs 20 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691))).map Grid.toRows)
private def box18909_0_gram176_run32 : Option (Grid 12) := box18909_0_gram176_run32Rows.map Grid.ofRows
private theorem box18909_0_gram176_run32_eq : (box18909_0_gram176_run0.bind (run row18909Orientation.signs 20 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691)) = box18909_0_gram176_run32 := by decide +kernel

private theorem box18909_0_gram176_run : box18909_0_gram174_right.bind (run row18909Orientation.signs 52 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691a4917491a9716471a951905140315021a480a840213072103210a1957194619421949174a093709364536152653276a1749154914391a9519031639021303210) = box18909_0_gram176_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691a4917491a9716471a951905140315021a480a840213072103210a1957194619421949174a093709364536152653276a1749154914391a9519031639021303210 box18909_0_gram176_run0_eq (box18909_0_gram176_run32_eq)

def box18909_0_gram176 : Tree 12 := .close 52 0xa06260a1a691a971a061a62121306120a2103210a19561946094a084917421747293605272a1a691a4917491a9716471a951905140315021a480a840213072103210a1957194619421949174a093709364536152653276a1749154914391a9519031639021303210
private theorem box18909_0_gram176_checked : box18909_0_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram176_run (by decide +kernel)

def box18909_0_gram174 : Tree 12 := .split 52 0xa195219492536152a05260526532a971a95190515021639021303210a3974296a1952194a2939253a971a9513210a3974296a195a0939253a052a491a971a951905121303210a397a395a19521944291a971a471a2714271a951725142966395a195759392537591 1 9 (122231588329511) box18909_0_gram175 box18909_0_gram176
private theorem box18909_0_gram174_checked : box18909_0_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram170_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram174_run box18909_0_gram174_left_eq box18909_0_gram174_right_eq box18909_0_gram175_checked box18909_0_gram176_checked

def box18909_0_gram170 : Tree 12 := .split 2 0x65937293 5 9 (144263862708803) box18909_0_gram171 box18909_0_gram174
private theorem box18909_0_gram170_checked : box18909_0_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram169_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram170_run box18909_0_gram170_left_eq box18909_0_gram170_right_eq box18909_0_gram171_checked box18909_0_gram174_checked

private def box18909_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram169_right.bind (run row18909Orientation.signs 23 0x21932130429692536492423132104296219321303210219392532130321021939253213032102193925343919031))).map Grid.toRows)
private def box18909_0_gram177_run0 : Option (Grid 12) := box18909_0_gram177_run0Rows.map Grid.ofRows
private theorem box18909_0_gram177_run0_eq : (box18909_0_gram169_right.bind (run row18909Orientation.signs 23 0x21932130429692536492423132104296219321303210219392532130321021939253213032102193925343919031)) = box18909_0_gram177_run0 := by decide +kernel

private theorem box18909_0_gram177_run : box18909_0_gram169_right.bind (run row18909Orientation.signs 23 0x21932130429692536492423132104296219321303210219392532130321021939253213032102193925343919031) = box18909_0_gram177_run0 :=
  box18909_0_gram177_run0_eq

private def box18909_0_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram177_run0 0 0 5 9 (144263862708803) false).map Grid.toRows)
private def box18909_0_gram177_left : Option (Grid 12) := box18909_0_gram177_leftRows.map Grid.ofRows
private theorem box18909_0_gram177_left_eq : splitChild? row18909Orientation.signs box18909_0_gram177_run0 0 0 5 9 (144263862708803) false = box18909_0_gram177_left := by decide +kernel

private def box18909_0_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram177_run0 0 0 5 9 (144263862708803) true).map Grid.toRows)
private def box18909_0_gram177_right : Option (Grid 12) := box18909_0_gram177_rightRows.map Grid.ofRows
private theorem box18909_0_gram177_right_eq : splitChild? row18909Orientation.signs box18909_0_gram177_run0 0 0 5 9 (144263862708803) true = box18909_0_gram177_right := by decide +kernel

private def box18909_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram177_left.bind (run row18909Orientation.signs 24 0x432121303210429621949253649242312130321042962194925364924231213032104296219492536492423121303210))).map Grid.toRows)
private def box18909_0_gram178_run0 : Option (Grid 12) := box18909_0_gram178_run0Rows.map Grid.ofRows
private theorem box18909_0_gram178_run0_eq : (box18909_0_gram177_left.bind (run row18909Orientation.signs 24 0x432121303210429621949253649242312130321042962194925364924231213032104296219492536492423121303210)) = box18909_0_gram178_run0 := by decide +kernel

private theorem box18909_0_gram178_run : box18909_0_gram177_left.bind (run row18909Orientation.signs 24 0x432121303210429621949253649242312130321042962194925364924231213032104296219492536492423121303210) = box18909_0_gram178_run0 :=
  box18909_0_gram178_run0_eq

def box18909_0_gram178 : Tree 12 := .close 24 0x432121303210429621949253649242312130321042962194925364924231213032104296219492536492423121303210
private theorem box18909_0_gram178_checked : box18909_0_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram177_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram178_run (by decide +kernel)

private def box18909_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram177_right.bind (run row18909Orientation.signs 32 0x63212130631032106194219460946152605265326391645190515021639021303210429661946593219392536492609261526052502163902130321042966593219392535491905150216390))).map Grid.toRows)
private def box18909_0_gram179_run0 : Option (Grid 12) := box18909_0_gram179_run0Rows.map Grid.ofRows
private theorem box18909_0_gram179_run0_eq : (box18909_0_gram177_right.bind (run row18909Orientation.signs 32 0x63212130631032106194219460946152605265326391645190515021639021303210429661946593219392536492609261526052502163902130321042966593219392535491905150216390)) = box18909_0_gram179_run0 := by decide +kernel

private def box18909_0_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram179_run0.bind (run row18909Orientation.signs 6 0x632121306310321061942194))).map Grid.toRows)
private def box18909_0_gram179_run32 : Option (Grid 12) := box18909_0_gram179_run32Rows.map Grid.ofRows
private theorem box18909_0_gram179_run32_eq : (box18909_0_gram179_run0.bind (run row18909Orientation.signs 6 0x632121306310321061942194)) = box18909_0_gram179_run32 := by decide +kernel

private theorem box18909_0_gram179_run : box18909_0_gram177_right.bind (run row18909Orientation.signs 38 0x63212130631032106194219460946152605265326391645190515021639021303210429661946593219392536492609261526052502163902130321042966593219392535491905150216390) = box18909_0_gram179_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x63212130631032106194219460946152605265326391645190515021639021303210429661946593219392536492609261526052502163902130321042966593219392535491905150216390 box18909_0_gram179_run0_eq (box18909_0_gram179_run32_eq)

def box18909_0_gram179 : Tree 12 := .close 38 0x63212130631032106194219460946152605265326391645190515021639021303210429661946593219392536492609261526052502163902130321042966593219392535491905150216390
private theorem box18909_0_gram179_checked : box18909_0_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram177_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram179_run (by decide +kernel)

def box18909_0_gram177 : Tree 12 := .split 23 0x21932130429692536492423132104296219321303210219392532130321021939253213032102193925343919031 5 9 (144263862708803) box18909_0_gram178 box18909_0_gram179
private theorem box18909_0_gram177_checked : box18909_0_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram177_run box18909_0_gram177_left_eq box18909_0_gram177_right_eq box18909_0_gram178_checked box18909_0_gram179_checked

def box18909_0_gram169 : Tree 12 := .split 13 0x9174749143519174749154919174749143717194917474919051 3 9 (-37428308195352) box18909_0_gram170 box18909_0_gram177
private theorem box18909_0_gram169_checked : box18909_0_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram165_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram169_run box18909_0_gram169_left_eq box18909_0_gram169_right_eq box18909_0_gram170_checked box18909_0_gram177_checked

def box18909_0_gram165 : Tree 12 := .split 0 0x0 1 9 (108831982392899) box18909_0_gram166 box18909_0_gram169
private theorem box18909_0_gram165_checked : box18909_0_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram165_run box18909_0_gram165_left_eq box18909_0_gram165_right_eq box18909_0_gram166_checked box18909_0_gram169_checked

private def box18909_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram164_right.bind (run row18909Orientation.signs 6 0x917461527491659242969253))).map Grid.toRows)
private def box18909_0_gram180_run0 : Option (Grid 12) := box18909_0_gram180_run0Rows.map Grid.ofRows
private theorem box18909_0_gram180_run0_eq : (box18909_0_gram164_right.bind (run row18909Orientation.signs 6 0x917461527491659242969253)) = box18909_0_gram180_run0 := by decide +kernel

private theorem box18909_0_gram180_run : box18909_0_gram164_right.bind (run row18909Orientation.signs 6 0x917461527491659242969253) = box18909_0_gram180_run0 :=
  box18909_0_gram180_run0_eq

private def box18909_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram180_run0 0 0 1 9 (109018277426226) false).map Grid.toRows)
private def box18909_0_gram180_left : Option (Grid 12) := box18909_0_gram180_leftRows.map Grid.ofRows
private theorem box18909_0_gram180_left_eq : splitChild? row18909Orientation.signs box18909_0_gram180_run0 0 0 1 9 (109018277426226) false = box18909_0_gram180_left := by decide +kernel

private def box18909_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram180_run0 0 0 1 9 (109018277426226) true).map Grid.toRows)
private def box18909_0_gram180_right : Option (Grid 12) := box18909_0_gram180_rightRows.map Grid.ofRows
private theorem box18909_0_gram180_right_eq : splitChild? row18909Orientation.signs box18909_0_gram180_run0 0 0 1 9 (109018277426226) true = box18909_0_gram180_right := by decide +kernel

private def box18909_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram180_left.bind (run row18909Orientation.signs 7 0x9251923121303210219392533291))).map Grid.toRows)
private def box18909_0_gram181_run0 : Option (Grid 12) := box18909_0_gram181_run0Rows.map Grid.ofRows
private theorem box18909_0_gram181_run0_eq : (box18909_0_gram180_left.bind (run row18909Orientation.signs 7 0x9251923121303210219392533291)) = box18909_0_gram181_run0 := by decide +kernel

private theorem box18909_0_gram181_run : box18909_0_gram180_left.bind (run row18909Orientation.signs 7 0x9251923121303210219392533291) = box18909_0_gram181_run0 :=
  box18909_0_gram181_run0_eq

def box18909_0_gram181 : Tree 12 := .close 7 0x9251923121303210219392533291
private theorem box18909_0_gram181_checked : box18909_0_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram180_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram181_run (by decide +kernel)

private def box18909_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram180_right.bind (run row18909Orientation.signs 32 0x602121602130612032102153536260525361605163215021213061203210619421949174506260526532749163916451605150216390213032104296619491749253605274916451905190315021213032106194219491746492749154914291425171949174749154919051))).map Grid.toRows)
private def box18909_0_gram182_run0 : Option (Grid 12) := box18909_0_gram182_run0Rows.map Grid.ofRows
private theorem box18909_0_gram182_run0_eq : (box18909_0_gram180_right.bind (run row18909Orientation.signs 32 0x602121602130612032102153536260525361605163215021213061203210619421949174506260526532749163916451605150216390213032104296619491749253605274916451905190315021213032106194219491746492749154914291425171949174749154919051)) = box18909_0_gram182_run0 := by decide +kernel

private def box18909_0_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram182_run0.bind (run row18909Orientation.signs 22 0x6021216021306120321021535362605253616051632150212130612032106194219491745062605265327491))).map Grid.toRows)
private def box18909_0_gram182_run32 : Option (Grid 12) := box18909_0_gram182_run32Rows.map Grid.ofRows
private theorem box18909_0_gram182_run32_eq : (box18909_0_gram182_run0.bind (run row18909Orientation.signs 22 0x6021216021306120321021535362605253616051632150212130612032106194219491745062605265327491)) = box18909_0_gram182_run32 := by decide +kernel

private theorem box18909_0_gram182_run : box18909_0_gram180_right.bind (run row18909Orientation.signs 54 0x602121602130612032102153536260525361605163215021213061203210619421949174506260526532749163916451605150216390213032104296619491749253605274916451905190315021213032106194219491746492749154914291425171949174749154919051) = box18909_0_gram182_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x602121602130612032102153536260525361605163215021213061203210619421949174506260526532749163916451605150216390213032104296619491749253605274916451905190315021213032106194219491746492749154914291425171949174749154919051 box18909_0_gram182_run0_eq (box18909_0_gram182_run32_eq)

def box18909_0_gram182 : Tree 12 := .close 54 0x602121602130612032102153536260525361605163215021213061203210619421949174506260526532749163916451605150216390213032104296619491749253605274916451905190315021213032106194219491746492749154914291425171949174749154919051
private theorem box18909_0_gram182_checked : box18909_0_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram180_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram182_run (by decide +kernel)

def box18909_0_gram180 : Tree 12 := .split 6 0x917461527491659242969253 1 9 (109018277426226) box18909_0_gram181 box18909_0_gram182
private theorem box18909_0_gram180_checked : box18909_0_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram180_run box18909_0_gram180_left_eq box18909_0_gram180_right_eq box18909_0_gram181_checked box18909_0_gram182_checked

def box18909_0_gram164 : Tree 12 := .split 2 0x92539532 5 9 (163054513363758) box18909_0_gram165 box18909_0_gram180
theorem box18909_0_gram164_checked : box18909_0_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram148_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram164_run box18909_0_gram164_left_eq box18909_0_gram164_right_eq box18909_0_gram165_checked box18909_0_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
