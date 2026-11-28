module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram196_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_3_gram212_run0 : Option (Grid 12) := box18909_3_gram212_run0Rows.map Grid.ofRows
private theorem box18909_3_gram212_run0_eq : (box18909_3_gram196_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_3_gram212_run0 := by decide +kernel

private theorem box18909_3_gram212_run : box18909_3_gram196_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_3_gram212_run0 :=
  box18909_3_gram212_run0_eq

private def box18909_3_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram212_run0 0 0 5 9 (163035836137501) false).map Grid.toRows)
private def box18909_3_gram212_left : Option (Grid 12) := box18909_3_gram212_leftRows.map Grid.ofRows
private theorem box18909_3_gram212_left_eq : splitChild? row18909Orientation.signs box18909_3_gram212_run0 0 0 5 9 (163035836137501) false = box18909_3_gram212_left := by decide +kernel

private def box18909_3_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram212_run0 0 0 5 9 (163035836137501) true).map Grid.toRows)
private def box18909_3_gram212_right : Option (Grid 12) := box18909_3_gram212_rightRows.map Grid.ofRows
private theorem box18909_3_gram212_right_eq : splitChild? row18909Orientation.signs box18909_3_gram212_run0 0 0 5 9 (163035836137501) true = box18909_3_gram212_right := by decide +kernel

private def box18909_3_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram212_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_3_gram213_run0 : Option (Grid 12) := box18909_3_gram213_run0Rows.map Grid.ofRows
private theorem box18909_3_gram213_run0_eq : (box18909_3_gram212_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_3_gram213_run0 := by decide +kernel

private theorem box18909_3_gram213_run : box18909_3_gram212_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_3_gram213_run0 :=
  box18909_3_gram213_run0_eq

private def box18909_3_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram213_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram213_left : Option (Grid 12) := box18909_3_gram213_leftRows.map Grid.ofRows
private theorem box18909_3_gram213_left_eq : splitChild? row18909Orientation.signs box18909_3_gram213_run0 0 0 1 9 (109769308644660) false = box18909_3_gram213_left := by decide +kernel

private def box18909_3_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram213_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram213_right : Option (Grid 12) := box18909_3_gram213_rightRows.map Grid.ofRows
private theorem box18909_3_gram213_right_eq : splitChild? row18909Orientation.signs box18909_3_gram213_run0 0 0 1 9 (109769308644660) true = box18909_3_gram213_right := by decide +kernel

private def box18909_3_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram213_left.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253605250212130321021939253213032102130321021939253213032102193925321303210219392534231439554919031))).map Grid.toRows)
private def box18909_3_gram214_run0 : Option (Grid 12) := box18909_3_gram214_run0Rows.map Grid.ofRows
private theorem box18909_3_gram214_run0_eq : (box18909_3_gram213_left.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253605250212130321021939253213032102130321021939253213032102193925321303210219392534231439554919031)) = box18909_3_gram214_run0 := by decide +kernel

private theorem box18909_3_gram214_run : box18909_3_gram213_left.bind (run row18909Orientation.signs 31 0x4296219392532130321021939253605250212130321021939253213032102130321021939253213032102193925321303210219392534231439554919031) = box18909_3_gram214_run0 :=
  box18909_3_gram214_run0_eq

private def box18909_3_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram214_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram214_left : Option (Grid 12) := box18909_3_gram214_leftRows.map Grid.ofRows
private theorem box18909_3_gram214_left_eq : splitChild? row18909Orientation.signs box18909_3_gram214_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram214_left := by decide +kernel

private def box18909_3_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram214_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram214_right : Option (Grid 12) := box18909_3_gram214_rightRows.map Grid.ofRows
private theorem box18909_3_gram214_right_eq : splitChild? row18909Orientation.signs box18909_3_gram214_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram214_right := by decide +kernel

private def box18909_3_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram214_left.bind (run row18909Orientation.signs 32 0x219392536052a97190519231502121303210a195219392536092a951923121303210a19521939253a971a95121303210a195219392537491a971a9519231213032106395a1956593719321939253a9719031))).map Grid.toRows)
private def box18909_3_gram215_run0 : Option (Grid 12) := box18909_3_gram215_run0Rows.map Grid.ofRows
private theorem box18909_3_gram215_run0_eq : (box18909_3_gram214_left.bind (run row18909Orientation.signs 32 0x219392536052a97190519231502121303210a195219392536092a951923121303210a19521939253a971a95121303210a195219392537491a971a9519231213032106395a1956593719321939253a9719031)) = box18909_3_gram215_run0 := by decide +kernel

private def box18909_3_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram215_run0.bind (run row18909Orientation.signs 9 0x219392536052a97190519231502121303210))).map Grid.toRows)
private def box18909_3_gram215_run32 : Option (Grid 12) := box18909_3_gram215_run32Rows.map Grid.ofRows
private theorem box18909_3_gram215_run32_eq : (box18909_3_gram215_run0.bind (run row18909Orientation.signs 9 0x219392536052a97190519231502121303210)) = box18909_3_gram215_run32 := by decide +kernel

private theorem box18909_3_gram215_run : box18909_3_gram214_left.bind (run row18909Orientation.signs 41 0x219392536052a97190519231502121303210a195219392536092a951923121303210a19521939253a971a95121303210a195219392537491a971a9519231213032106395a1956593719321939253a9719031) = box18909_3_gram215_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x219392536052a97190519231502121303210a195219392536092a951923121303210a19521939253a971a95121303210a195219392537491a971a9519231213032106395a1956593719321939253a9719031 box18909_3_gram215_run0_eq (box18909_3_gram215_run32_eq)

private def box18909_3_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram215_run32 0 0 5 9 (145445628588731) false).map Grid.toRows)
private def box18909_3_gram215_left : Option (Grid 12) := box18909_3_gram215_leftRows.map Grid.ofRows
private theorem box18909_3_gram215_left_eq : splitChild? row18909Orientation.signs box18909_3_gram215_run32 0 0 5 9 (145445628588731) false = box18909_3_gram215_left := by decide +kernel

private def box18909_3_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram215_run32 0 0 5 9 (145445628588731) true).map Grid.toRows)
private def box18909_3_gram215_right : Option (Grid 12) := box18909_3_gram215_rightRows.map Grid.ofRows
private theorem box18909_3_gram215_right_eq : splitChild? row18909Orientation.signs box18909_3_gram215_run32 0 0 5 9 (145445628588731) true = box18909_3_gram215_right := by decide +kernel

private def box18909_3_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram215_left.bind (run row18909Orientation.signs 32 0x6152653263916321213032106194219361526532639192616451619464a1a6916431a1956194645361526532a4914391a971a9516390a49563954395a1955491))).map Grid.toRows)
private def box18909_3_gram216_run0 : Option (Grid 12) := box18909_3_gram216_run0Rows.map Grid.ofRows
private theorem box18909_3_gram216_run0_eq : (box18909_3_gram215_left.bind (run row18909Orientation.signs 32 0x6152653263916321213032106194219361526532639192616451619464a1a6916431a1956194645361526532a4914391a971a9516390a49563954395a1955491)) = box18909_3_gram216_run0 := by decide +kernel

private theorem box18909_3_gram216_run : box18909_3_gram215_left.bind (run row18909Orientation.signs 32 0x6152653263916321213032106194219361526532639192616451619464a1a6916431a1956194645361526532a4914391a971a9516390a49563954395a1955491) = box18909_3_gram216_run0 :=
  box18909_3_gram216_run0_eq

def box18909_3_gram216 : Tree 12 := .close 32 0x6152653263916321213032106194219361526532639192616451619464a1a6916431a1956194645361526532a4914391a971a9516390a49563954395a1955491
private theorem box18909_3_gram216_checked : box18909_3_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram215_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram216_run (by decide +kernel)

private def box18909_3_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram215_right.bind (run row18909Orientation.signs 32 0x605260426432423160314031432150216390213032104296647561942193645392534392615260526532913275a17691439142919231502163902130321063954395a195619576937593219392536392609261526052653275915491a9519251905192315021639021303210))).map Grid.toRows)
private def box18909_3_gram217_run0 : Option (Grid 12) := box18909_3_gram217_run0Rows.map Grid.ofRows
private theorem box18909_3_gram217_run0_eq : (box18909_3_gram215_right.bind (run row18909Orientation.signs 32 0x605260426432423160314031432150216390213032104296647561942193645392534392615260526532913275a17691439142919231502163902130321063954395a195619576937593219392536392609261526052653275915491a9519251905192315021639021303210)) = box18909_3_gram217_run0 := by decide +kernel

private def box18909_3_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram217_run0.bind (run row18909Orientation.signs 22 0x6052604264324231603140314321502163902130321042966475619421936453925343926152605265329132))).map Grid.toRows)
private def box18909_3_gram217_run32 : Option (Grid 12) := box18909_3_gram217_run32Rows.map Grid.ofRows
private theorem box18909_3_gram217_run32_eq : (box18909_3_gram217_run0.bind (run row18909Orientation.signs 22 0x6052604264324231603140314321502163902130321042966475619421936453925343926152605265329132)) = box18909_3_gram217_run32 := by decide +kernel

private theorem box18909_3_gram217_run : box18909_3_gram215_right.bind (run row18909Orientation.signs 54 0x605260426432423160314031432150216390213032104296647561942193645392534392615260526532913275a17691439142919231502163902130321063954395a195619576937593219392536392609261526052653275915491a9519251905192315021639021303210) = box18909_3_gram217_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x605260426432423160314031432150216390213032104296647561942193645392534392615260526532913275a17691439142919231502163902130321063954395a195619576937593219392536392609261526052653275915491a9519251905192315021639021303210 box18909_3_gram217_run0_eq (box18909_3_gram217_run32_eq)

def box18909_3_gram217 : Tree 12 := .close 54 0x605260426432423160314031432150216390213032104296647561942193645392534392615260526532913275a17691439142919231502163902130321063954395a195619576937593219392536392609261526052653275915491a9519251905192315021639021303210
private theorem box18909_3_gram217_checked : box18909_3_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram215_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram217_run (by decide +kernel)

def box18909_3_gram215 : Tree 12 := .split 41 0x219392536052a97190519231502121303210a195219392536092a951923121303210a19521939253a971a95121303210a195219392537491a971a9519231213032106395a1956593719321939253a9719031 5 9 (145445628588731) box18909_3_gram216 box18909_3_gram217
private theorem box18909_3_gram215_checked : box18909_3_gram215.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram214_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram215_run box18909_3_gram215_left_eq box18909_3_gram215_right_eq box18909_3_gram216_checked box18909_3_gram217_checked

private def box18909_3_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram214_right.bind (run row18909Orientation.signs 16 0x4321213032104296649321939253639243925391429132919231639021303210))).map Grid.toRows)
private def box18909_3_gram218_run0 : Option (Grid 12) := box18909_3_gram218_run0Rows.map Grid.ofRows
private theorem box18909_3_gram218_run0_eq : (box18909_3_gram214_right.bind (run row18909Orientation.signs 16 0x4321213032104296649321939253639243925391429132919231639021303210)) = box18909_3_gram218_run0 := by decide +kernel

private theorem box18909_3_gram218_run : box18909_3_gram214_right.bind (run row18909Orientation.signs 16 0x4321213032104296649321939253639243925391429132919231639021303210) = box18909_3_gram218_run0 :=
  box18909_3_gram218_run0_eq

def box18909_3_gram218 : Tree 12 := .close 16 0x4321213032104296649321939253639243925391429132919231639021303210
private theorem box18909_3_gram218_checked : box18909_3_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram214_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram218_run (by decide +kernel)

def box18909_3_gram214 : Tree 12 := .split 31 0x4296219392532130321021939253605250212130321021939253213032102130321021939253213032102193925321303210219392534231439554919031 3 9 (-40382935357843) box18909_3_gram215 box18909_3_gram218
private theorem box18909_3_gram214_checked : box18909_3_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram213_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram214_run box18909_3_gram214_left_eq box18909_3_gram214_right_eq box18909_3_gram215_checked box18909_3_gram218_checked

private def box18909_3_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram213_right.bind (run row18909Orientation.signs 12 0x917474914351917474915491437198417194917481937491))).map Grid.toRows)
private def box18909_3_gram219_run0 : Option (Grid 12) := box18909_3_gram219_run0Rows.map Grid.ofRows
private theorem box18909_3_gram219_run0_eq : (box18909_3_gram213_right.bind (run row18909Orientation.signs 12 0x917474914351917474915491437198417194917481937491)) = box18909_3_gram219_run0 := by decide +kernel

private theorem box18909_3_gram219_run : box18909_3_gram213_right.bind (run row18909Orientation.signs 12 0x917474914351917474915491437198417194917481937491) = box18909_3_gram219_run0 :=
  box18909_3_gram219_run0_eq

private def box18909_3_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram219_run0 0 0 3 9 (-40382935357843) false).map Grid.toRows)
private def box18909_3_gram219_left : Option (Grid 12) := box18909_3_gram219_leftRows.map Grid.ofRows
private theorem box18909_3_gram219_left_eq : splitChild? row18909Orientation.signs box18909_3_gram219_run0 0 0 3 9 (-40382935357843) false = box18909_3_gram219_left := by decide +kernel

private def box18909_3_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram219_run0 0 0 3 9 (-40382935357843) true).map Grid.toRows)
private def box18909_3_gram219_right : Option (Grid 12) := box18909_3_gram219_rightRows.map Grid.ofRows
private theorem box18909_3_gram219_right_eq : splitChild? row18909Orientation.signs box18909_3_gram219_run0 0 0 3 9 (-40382935357843) true = box18909_3_gram219_right := by decide +kernel

private def box18909_3_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram219_left.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
private def box18909_3_gram220_run0 : Option (Grid 12) := box18909_3_gram220_run0Rows.map Grid.ofRows
private theorem box18909_3_gram220_run0_eq : (box18909_3_gram219_left.bind (run row18909Orientation.signs 1 0x6593)) = box18909_3_gram220_run0 := by decide +kernel

private theorem box18909_3_gram220_run : box18909_3_gram219_left.bind (run row18909Orientation.signs 1 0x6593) = box18909_3_gram220_run0 :=
  box18909_3_gram220_run0_eq

private def box18909_3_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram220_run0 0 0 5 9 (145445628588731) false).map Grid.toRows)
private def box18909_3_gram220_left : Option (Grid 12) := box18909_3_gram220_leftRows.map Grid.ofRows
private theorem box18909_3_gram220_left_eq : splitChild? row18909Orientation.signs box18909_3_gram220_run0 0 0 5 9 (145445628588731) false = box18909_3_gram220_left := by decide +kernel

private def box18909_3_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram220_run0 0 0 5 9 (145445628588731) true).map Grid.toRows)
private def box18909_3_gram220_right : Option (Grid 12) := box18909_3_gram220_rightRows.map Grid.ofRows
private theorem box18909_3_gram220_right_eq : splitChild? row18909Orientation.signs box18909_3_gram220_run0 0 0 5 9 (145445628588731) true = box18909_3_gram220_right := by decide +kernel

private def box18909_3_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram220_left.bind (run row18909Orientation.signs 8 0xa1956532a97163906395a19592539051))).map Grid.toRows)
private def box18909_3_gram221_run0 : Option (Grid 12) := box18909_3_gram221_run0Rows.map Grid.ofRows
private theorem box18909_3_gram221_run0_eq : (box18909_3_gram220_left.bind (run row18909Orientation.signs 8 0xa1956532a97163906395a19592539051)) = box18909_3_gram221_run0 := by decide +kernel

private theorem box18909_3_gram221_run : box18909_3_gram220_left.bind (run row18909Orientation.signs 8 0xa1956532a97163906395a19592539051) = box18909_3_gram221_run0 :=
  box18909_3_gram221_run0_eq

private def box18909_3_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram221_run0 0 0 1 9 (121818760297405) false).map Grid.toRows)
private def box18909_3_gram221_left : Option (Grid 12) := box18909_3_gram221_leftRows.map Grid.ofRows
private theorem box18909_3_gram221_left_eq : splitChild? row18909Orientation.signs box18909_3_gram221_run0 0 0 1 9 (121818760297405) false = box18909_3_gram221_left := by decide +kernel

private def box18909_3_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram221_run0 0 0 1 9 (121818760297405) true).map Grid.toRows)
private def box18909_3_gram221_right : Option (Grid 12) := box18909_3_gram221_rightRows.map Grid.ofRows
private theorem box18909_3_gram221_right_eq : splitChild? row18909Orientation.signs box18909_3_gram221_run0 0 0 1 9 (121818760297405) true = box18909_3_gram221_right := by decide +kernel

private def box18909_3_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram221_left.bind (run row18909Orientation.signs 32 0x321032962196619492639253536261526532632121306420632032106194219460946093645392536152653263914231403163903290429661946453549143919031))).map Grid.toRows)
private def box18909_3_gram222_run0 : Option (Grid 12) := box18909_3_gram222_run0Rows.map Grid.ofRows
private theorem box18909_3_gram222_run0_eq : (box18909_3_gram221_left.bind (run row18909Orientation.signs 32 0x321032962196619492639253536261526532632121306420632032106194219460946093645392536152653263914231403163903290429661946453549143919031)) = box18909_3_gram222_run0 := by decide +kernel

private def box18909_3_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram222_run0.bind (run row18909Orientation.signs 1 0x3210))).map Grid.toRows)
private def box18909_3_gram222_run32 : Option (Grid 12) := box18909_3_gram222_run32Rows.map Grid.ofRows
private theorem box18909_3_gram222_run32_eq : (box18909_3_gram222_run0.bind (run row18909Orientation.signs 1 0x3210)) = box18909_3_gram222_run32 := by decide +kernel

private theorem box18909_3_gram222_run : box18909_3_gram221_left.bind (run row18909Orientation.signs 33 0x321032962196619492639253536261526532632121306420632032106194219460946093645392536152653263914231403163903290429661946453549143919031) = box18909_3_gram222_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x321032962196619492639253536261526532632121306420632032106194219460946093645392536152653263914231403163903290429661946453549143919031 box18909_3_gram222_run0_eq (box18909_3_gram222_run32_eq)

def box18909_3_gram222 : Tree 12 := .close 33 0x321032962196619492639253536261526532632121306420632032106194219460946093645392536152653263914231403163903290429661946453549143919031
private theorem box18909_3_gram222_checked : box18909_3_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram221_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram222_run (by decide +kernel)

private def box18909_3_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram221_right.bind (run row18909Orientation.signs 31 0x924121303210429692a52194a29364539253653263914391a971534163903290a3974296a395a19571946194917464534253749154914391a97190519031))).map Grid.toRows)
private def box18909_3_gram223_run0 : Option (Grid 12) := box18909_3_gram223_run0Rows.map Grid.ofRows
private theorem box18909_3_gram223_run0_eq : (box18909_3_gram221_right.bind (run row18909Orientation.signs 31 0x924121303210429692a52194a29364539253653263914391a971534163903290a3974296a395a19571946194917464534253749154914391a97190519031)) = box18909_3_gram223_run0 := by decide +kernel

private theorem box18909_3_gram223_run : box18909_3_gram221_right.bind (run row18909Orientation.signs 31 0x924121303210429692a52194a29364539253653263914391a971534163903290a3974296a395a19571946194917464534253749154914391a97190519031) = box18909_3_gram223_run0 :=
  box18909_3_gram223_run0_eq

def box18909_3_gram223 : Tree 12 := .close 31 0x924121303210429692a52194a29364539253653263914391a971534163903290a3974296a395a19571946194917464534253749154914391a97190519031
private theorem box18909_3_gram223_checked : box18909_3_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram221_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram223_run (by decide +kernel)

def box18909_3_gram221 : Tree 12 := .split 8 0xa1956532a97163906395a19592539051 1 9 (121818760297405) box18909_3_gram222 box18909_3_gram223
private theorem box18909_3_gram221_checked : box18909_3_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram220_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram221_run box18909_3_gram221_left_eq box18909_3_gram221_right_eq box18909_3_gram222_checked box18909_3_gram223_checked

private def box18909_3_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram220_right.bind (run row18909Orientation.signs 16 0xa397a195a9714271a951a1957291a971a471725142966395a195759392537591))).map Grid.toRows)
private def box18909_3_gram224_run0 : Option (Grid 12) := box18909_3_gram224_run0Rows.map Grid.ofRows
private theorem box18909_3_gram224_run0_eq : (box18909_3_gram220_right.bind (run row18909Orientation.signs 16 0xa397a195a9714271a951a1957291a971a471725142966395a195759392537591)) = box18909_3_gram224_run0 := by decide +kernel

private theorem box18909_3_gram224_run : box18909_3_gram220_right.bind (run row18909Orientation.signs 16 0xa397a195a9714271a951a1957291a971a471725142966395a195759392537591) = box18909_3_gram224_run0 :=
  box18909_3_gram224_run0_eq

private def box18909_3_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram224_run0 0 0 1 9 (121818760297405) false).map Grid.toRows)
private def box18909_3_gram224_left : Option (Grid 12) := box18909_3_gram224_leftRows.map Grid.ofRows
private theorem box18909_3_gram224_left_eq : splitChild? row18909Orientation.signs box18909_3_gram224_run0 0 0 1 9 (121818760297405) false = box18909_3_gram224_left := by decide +kernel

private def box18909_3_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram224_run0 0 0 1 9 (121818760297405) true).map Grid.toRows)
private def box18909_3_gram224_right : Option (Grid 12) := box18909_3_gram224_rightRows.map Grid.ofRows
private theorem box18909_3_gram224_right_eq : splitChild? row18909Orientation.signs box18909_3_gram224_run0 0 0 1 9 (121818760297405) true = box18909_3_gram224_right := by decide +kernel

private def box18909_3_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram224_left.bind (run row18909Orientation.signs 32 0x40b8b496b0966052b93260a1a69164916451502132902130b3a8619492536152653290a1a031403163903290a84064a9a497a397a195a093a052a4915491a3914391a291a971a9519031))).map Grid.toRows)
private def box18909_3_gram225_run0 : Option (Grid 12) := box18909_3_gram225_run0Rows.map Grid.ofRows
private theorem box18909_3_gram225_run0_eq : (box18909_3_gram224_left.bind (run row18909Orientation.signs 32 0x40b8b496b0966052b93260a1a69164916451502132902130b3a8619492536152653290a1a031403163903290a84064a9a497a397a195a093a052a4915491a3914391a291a971a9519031)) = box18909_3_gram225_run0 := by decide +kernel

private def box18909_3_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram225_run0.bind (run row18909Orientation.signs 5 0x40b8b496b0966052b932))).map Grid.toRows)
private def box18909_3_gram225_run32 : Option (Grid 12) := box18909_3_gram225_run32Rows.map Grid.ofRows
private theorem box18909_3_gram225_run32_eq : (box18909_3_gram225_run0.bind (run row18909Orientation.signs 5 0x40b8b496b0966052b932)) = box18909_3_gram225_run32 := by decide +kernel

private theorem box18909_3_gram225_run : box18909_3_gram224_left.bind (run row18909Orientation.signs 37 0x40b8b496b0966052b93260a1a69164916451502132902130b3a8619492536152653290a1a031403163903290a84064a9a497a397a195a093a052a4915491a3914391a291a971a9519031) = box18909_3_gram225_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x40b8b496b0966052b93260a1a69164916451502132902130b3a8619492536152653290a1a031403163903290a84064a9a497a397a195a093a052a4915491a3914391a291a971a9519031 box18909_3_gram225_run0_eq (box18909_3_gram225_run32_eq)

def box18909_3_gram225 : Tree 12 := .close 37 0x40b8b496b0966052b93260a1a69164916451502132902130b3a8619492536152653290a1a031403163903290a84064a9a497a397a195a093a052a4915491a3914391a291a971a9519031
private theorem box18909_3_gram225_checked : box18909_3_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram224_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram225_run (by decide +kernel)

private def box18909_3_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram224_right.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a172a1a8917591a491749154914391a2917291a971a471a9519051403150216390984021303210a195b19481947194219491748193749143914291a95190519031))).map Grid.toRows)
private def box18909_3_gram226_run0 : Option (Grid 12) := box18909_3_gram226_run0Rows.map Grid.ofRows
private theorem box18909_3_gram226_run0_eq : (box18909_3_gram224_right.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a172a1a8917591a491749154914391a2917291a971a471a9519051403150216390984021303210a195b19481947194219491748193749143914291a95190519031)) = box18909_3_gram226_run0 := by decide +kernel

private def box18909_3_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram226_run0.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a1))).map Grid.toRows)
private def box18909_3_gram226_run32 : Option (Grid 12) := box18909_3_gram226_run32Rows.map Grid.ofRows
private theorem box18909_3_gram226_run32_eq : (box18909_3_gram226_run0.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a1)) = box18909_3_gram226_run32 := by decide +kernel

private def box18909_3_gram226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram226_run32.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971))).map Grid.toRows)
private def box18909_3_gram226_run64 : Option (Grid 12) := box18909_3_gram226_run64Rows.map Grid.ofRows
private theorem box18909_3_gram226_run64_eq : (box18909_3_gram226_run32.bind (run row18909Orientation.signs 32 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971)) = box18909_3_gram226_run64 := by decide +kernel

private def box18909_3_gram226_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram226_run64.bind (run row18909Orientation.signs 21 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a480))).map Grid.toRows)
private def box18909_3_gram226_run96 : Option (Grid 12) := box18909_3_gram226_run96Rows.map Grid.ofRows
private theorem box18909_3_gram226_run96_eq : (box18909_3_gram226_run64.bind (run row18909Orientation.signs 21 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a480)) = box18909_3_gram226_run96 := by decide +kernel

private theorem box18909_3_gram226_run : box18909_3_gram224_right.bind (run row18909Orientation.signs 117 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a172a1a8917591a491749154914391a2917291a971a471a9519051403150216390984021303210a195b19481947194219491748193749143914291a95190519031) = box18909_3_gram226_run96 :=
  run_from_eq row18909Orientation.signs 32 85 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a172a1a8917591a491749154914391a2917291a971a471a9519051403150216390984021303210a195b19481947194219491748193749143914291a95190519031 box18909_3_gram226_run0_eq (run_from_eq row18909Orientation.signs 32 53 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a1 box18909_3_gram226_run32_eq (run_from_eq row18909Orientation.signs 32 21 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971 box18909_3_gram226_run64_eq (box18909_3_gram226_run96_eq)))

def box18909_3_gram226 : Tree 12 := .close 117 0xb043b462b362b0626052b43260a164914391a671b2714271b76172614031762163215021b4a06390a48021303210b3a843a8b498429661946094a384a08491742174b183b0739253b062a3526152a0526052653272a190a170a160a1a6917691a491749163914391a971b271a271b76164514031762150216390a480a840984021303210b3a8b1a7a3975397429672a5a1956194a084917421747293645392536152a0526052653275a172a1a8917591a491749154914391a2917291a971a471a9519051403150216390984021303210a195b19481947194219491748193749143914291a95190519031
private theorem box18909_3_gram226_checked : box18909_3_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram224_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram226_run (by decide +kernel)

def box18909_3_gram224 : Tree 12 := .split 16 0xa397a195a9714271a951a1957291a971a471725142966395a195759392537591 1 9 (121818760297405) box18909_3_gram225 box18909_3_gram226
private theorem box18909_3_gram224_checked : box18909_3_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram220_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram224_run box18909_3_gram224_left_eq box18909_3_gram224_right_eq box18909_3_gram225_checked box18909_3_gram226_checked

def box18909_3_gram220 : Tree 12 := .split 1 0x6593 5 9 (145445628588731) box18909_3_gram221 box18909_3_gram224
private theorem box18909_3_gram220_checked : box18909_3_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram219_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram220_run box18909_3_gram220_left_eq box18909_3_gram220_right_eq box18909_3_gram221_checked box18909_3_gram224_checked

private def box18909_3_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram219_right.bind (run row18909Orientation.signs 14 0x42962130321021939253213032102193925332102193925343919031))).map Grid.toRows)
private def box18909_3_gram227_run0 : Option (Grid 12) := box18909_3_gram227_run0Rows.map Grid.ofRows
private theorem box18909_3_gram227_run0_eq : (box18909_3_gram219_right.bind (run row18909Orientation.signs 14 0x42962130321021939253213032102193925332102193925343919031)) = box18909_3_gram227_run0 := by decide +kernel

private theorem box18909_3_gram227_run : box18909_3_gram219_right.bind (run row18909Orientation.signs 14 0x42962130321021939253213032102193925332102193925343919031) = box18909_3_gram227_run0 :=
  box18909_3_gram227_run0_eq

private def box18909_3_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram227_run0 0 0 5 9 (145445628588731) false).map Grid.toRows)
private def box18909_3_gram227_left : Option (Grid 12) := box18909_3_gram227_leftRows.map Grid.ofRows
private theorem box18909_3_gram227_left_eq : splitChild? row18909Orientation.signs box18909_3_gram227_run0 0 0 5 9 (145445628588731) false = box18909_3_gram227_left := by decide +kernel

private def box18909_3_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram227_run0 0 0 5 9 (145445628588731) true).map Grid.toRows)
private def box18909_3_gram227_right : Option (Grid 12) := box18909_3_gram227_rightRows.map Grid.ofRows
private theorem box18909_3_gram227_right_eq : splitChild? row18909Orientation.signs box18909_3_gram227_run0 0 0 5 9 (145445628588731) true = box18909_3_gram227_right := by decide +kernel

private def box18909_3_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram227_left.bind (run row18909Orientation.signs 32 0x4321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219465939253649242312130321042962193925364925491423121303210))).map Grid.toRows)
private def box18909_3_gram228_run0 : Option (Grid 12) := box18909_3_gram228_run0Rows.map Grid.ofRows
private theorem box18909_3_gram228_run0_eq : (box18909_3_gram227_left.bind (run row18909Orientation.signs 32 0x4321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219465939253649242312130321042962193925364925491423121303210)) = box18909_3_gram228_run0 := by decide +kernel

private def box18909_3_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram228_run0.bind (run row18909Orientation.signs 8 0x43212130321042962194645392536532))).map Grid.toRows)
private def box18909_3_gram228_run32 : Option (Grid 12) := box18909_3_gram228_run32Rows.map Grid.ofRows
private theorem box18909_3_gram228_run32_eq : (box18909_3_gram228_run0.bind (run row18909Orientation.signs 8 0x43212130321042962194645392536532)) = box18909_3_gram228_run32 := by decide +kernel

private theorem box18909_3_gram228_run : box18909_3_gram227_left.bind (run row18909Orientation.signs 40 0x4321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219465939253649242312130321042962193925364925491423121303210) = box18909_3_gram228_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x4321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219465939253649242312130321042962193925364925491423121303210 box18909_3_gram228_run0_eq (box18909_3_gram228_run32_eq)

def box18909_3_gram228 : Tree 12 := .close 40 0x4321213032104296219464539253653263914231639021303210429661942194925364926052905142315021213032104296219465939253649242312130321042962193925364925491423121303210
private theorem box18909_3_gram228_checked : box18909_3_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram227_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram228_run (by decide +kernel)

private def box18909_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram227_right.bind (run row18909Orientation.signs 32 0x6152653263216390213032106194609421939253615260526532639164519051605150212130321061942193925364926152653242316390213032104296639565932193925360525491502121303210))).map Grid.toRows)
private def box18909_3_gram229_run0 : Option (Grid 12) := box18909_3_gram229_run0Rows.map Grid.ofRows
private theorem box18909_3_gram229_run0_eq : (box18909_3_gram227_right.bind (run row18909Orientation.signs 32 0x6152653263216390213032106194609421939253615260526532639164519051605150212130321061942193925364926152653242316390213032104296639565932193925360525491502121303210)) = box18909_3_gram229_run0 := by decide +kernel

private def box18909_3_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram229_run0.bind (run row18909Orientation.signs 8 0x61526532632163902130321061946094))).map Grid.toRows)
private def box18909_3_gram229_run32 : Option (Grid 12) := box18909_3_gram229_run32Rows.map Grid.ofRows
private theorem box18909_3_gram229_run32_eq : (box18909_3_gram229_run0.bind (run row18909Orientation.signs 8 0x61526532632163902130321061946094)) = box18909_3_gram229_run32 := by decide +kernel

private theorem box18909_3_gram229_run : box18909_3_gram227_right.bind (run row18909Orientation.signs 40 0x6152653263216390213032106194609421939253615260526532639164519051605150212130321061942193925364926152653242316390213032104296639565932193925360525491502121303210) = box18909_3_gram229_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x6152653263216390213032106194609421939253615260526532639164519051605150212130321061942193925364926152653242316390213032104296639565932193925360525491502121303210 box18909_3_gram229_run0_eq (box18909_3_gram229_run32_eq)

def box18909_3_gram229 : Tree 12 := .close 40 0x6152653263216390213032106194609421939253615260526532639164519051605150212130321061942193925364926152653242316390213032104296639565932193925360525491502121303210
private theorem box18909_3_gram229_checked : box18909_3_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram227_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram229_run (by decide +kernel)

def box18909_3_gram227 : Tree 12 := .split 14 0x42962130321021939253213032102193925332102193925343919031 5 9 (145445628588731) box18909_3_gram228 box18909_3_gram229
private theorem box18909_3_gram227_checked : box18909_3_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram219_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram227_run box18909_3_gram227_left_eq box18909_3_gram227_right_eq box18909_3_gram228_checked box18909_3_gram229_checked

def box18909_3_gram219 : Tree 12 := .split 12 0x917474914351917474915491437198417194917481937491 3 9 (-40382935357843) box18909_3_gram220 box18909_3_gram227
private theorem box18909_3_gram219_checked : box18909_3_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram213_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram219_run box18909_3_gram219_left_eq box18909_3_gram219_right_eq box18909_3_gram220_checked box18909_3_gram227_checked

def box18909_3_gram213 : Tree 12 := .split 1 0x9051 1 9 (109769308644660) box18909_3_gram214 box18909_3_gram219
private theorem box18909_3_gram213_checked : box18909_3_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram212_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram213_run box18909_3_gram213_left_eq box18909_3_gram213_right_eq box18909_3_gram214_checked box18909_3_gram219_checked

private def box18909_3_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram212_right.bind (run row18909Orientation.signs 7 0x6592615295324296925365929251))).map Grid.toRows)
private def box18909_3_gram230_run0 : Option (Grid 12) := box18909_3_gram230_run0Rows.map Grid.ofRows
private theorem box18909_3_gram230_run0_eq : (box18909_3_gram212_right.bind (run row18909Orientation.signs 7 0x6592615295324296925365929251)) = box18909_3_gram230_run0 := by decide +kernel

private theorem box18909_3_gram230_run : box18909_3_gram212_right.bind (run row18909Orientation.signs 7 0x6592615295324296925365929251) = box18909_3_gram230_run0 :=
  box18909_3_gram230_run0_eq

private def box18909_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram230_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram230_left : Option (Grid 12) := box18909_3_gram230_leftRows.map Grid.ofRows
private theorem box18909_3_gram230_left_eq : splitChild? row18909Orientation.signs box18909_3_gram230_run0 0 0 1 9 (109769308644660) false = box18909_3_gram230_left := by decide +kernel

private def box18909_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram230_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram230_right : Option (Grid 12) := box18909_3_gram230_rightRows.map Grid.ofRows
private theorem box18909_3_gram230_right_eq : splitChild? row18909Orientation.signs box18909_3_gram230_run0 0 0 1 9 (109769308644660) true = box18909_3_gram230_right := by decide +kernel

private def box18909_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram230_left.bind (run row18909Orientation.signs 6 0x915292519231213032102193))).map Grid.toRows)
private def box18909_3_gram231_run0 : Option (Grid 12) := box18909_3_gram231_run0Rows.map Grid.ofRows
private theorem box18909_3_gram231_run0_eq : (box18909_3_gram230_left.bind (run row18909Orientation.signs 6 0x915292519231213032102193)) = box18909_3_gram231_run0 := by decide +kernel

private theorem box18909_3_gram231_run : box18909_3_gram230_left.bind (run row18909Orientation.signs 6 0x915292519231213032102193) = box18909_3_gram231_run0 :=
  box18909_3_gram231_run0_eq

def box18909_3_gram231 : Tree 12 := .close 6 0x915292519231213032102193
private theorem box18909_3_gram231_checked : box18909_3_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram230_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram231_run (by decide +kernel)

private def box18909_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram230_right.bind (run row18909Orientation.signs 32 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451213032104296a1956194917492536152953274915491a971a951645121303210a1956194219491746492749154914291a9714251819471949174819374915491))).map Grid.toRows)
private def box18909_3_gram232_run0 : Option (Grid 12) := box18909_3_gram232_run0Rows.map Grid.ofRows
private theorem box18909_3_gram232_run0_eq : (box18909_3_gram230_right.bind (run row18909Orientation.signs 32 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451213032104296a1956194917492536152953274915491a971a951645121303210a1956194219491746492749154914291a9714251819471949174819374915491)) = box18909_3_gram232_run0 := by decide +kernel

private def box18909_3_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram232_run0.bind (run row18909Orientation.signs 32 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451))).map Grid.toRows)
private def box18909_3_gram232_run32 : Option (Grid 12) := box18909_3_gram232_run32Rows.map Grid.ofRows
private theorem box18909_3_gram232_run32_eq : (box18909_3_gram232_run0.bind (run row18909Orientation.signs 32 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451)) = box18909_3_gram232_run32 := by decide +kernel

private def box18909_3_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram232_run32.bind (run row18909Orientation.signs 25 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051))).map Grid.toRows)
private def box18909_3_gram232_run64 : Option (Grid 12) := box18909_3_gram232_run64Rows.map Grid.ofRows
private theorem box18909_3_gram232_run64_eq : (box18909_3_gram232_run32.bind (run row18909Orientation.signs 25 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051)) = box18909_3_gram232_run64 := by decide +kernel

private theorem box18909_3_gram232_run : box18909_3_gram230_right.bind (run row18909Orientation.signs 89 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451213032104296a1956194917492536152953274915491a971a951645121303210a1956194219491746492749154914291a9714251819471949174819374915491) = box18909_3_gram232_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451213032104296a1956194917492536152953274915491a971a951645121303210a1956194219491746492749154914291a9714251819471949174819374915491 box18909_3_gram232_run0_eq (run_from_eq row18909Orientation.signs 32 25 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451 box18909_3_gram232_run32_eq (box18909_3_gram232_run64_eq))

def box18909_3_gram232 : Tree 12 := .close 89 0x813080baa0b8b062a0526052a2616051a6215021a840213061203210a497b2a621945062a052a491a971a261a95160514051a6212130612032104296a1956592506260529532a691a471a261a9516051502121303210a1956194219491749253659261529532a6917491a291a971a9516451213032104296a1956194917492536152953274915491a971a951645121303210a1956194219491746492749154914291a9714251819471949174819374915491
private theorem box18909_3_gram232_checked : box18909_3_gram232.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram230_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram232_run (by decide +kernel)

def box18909_3_gram230 : Tree 12 := .split 7 0x6592615295324296925365929251 1 9 (109769308644660) box18909_3_gram231 box18909_3_gram232
private theorem box18909_3_gram230_checked : box18909_3_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram212_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram230_run box18909_3_gram230_left_eq box18909_3_gram230_right_eq box18909_3_gram231_checked box18909_3_gram232_checked

def box18909_3_gram212 : Tree 12 := .split 1 0x9174 5 9 (163035836137501) box18909_3_gram213 box18909_3_gram230
theorem box18909_3_gram212_checked : box18909_3_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram196_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram212_run box18909_3_gram212_left_eq box18909_3_gram212_right_eq box18909_3_gram213_checked box18909_3_gram230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
