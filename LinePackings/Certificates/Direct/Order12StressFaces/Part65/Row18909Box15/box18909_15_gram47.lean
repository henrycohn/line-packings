module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram37_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_15_gram47_run0 : Option (Grid 12) := box18909_15_gram47_run0Rows.map Grid.ofRows
private theorem box18909_15_gram47_run0_eq : (box18909_15_gram37_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_15_gram47_run0 := by decide +kernel

private theorem box18909_15_gram47_run : box18909_15_gram37_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_15_gram47_run0 :=
  box18909_15_gram47_run0_eq

private def box18909_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram47_run0 0 0 1 9 (46746507445650) false).map Grid.toRows)
private def box18909_15_gram47_left : Option (Grid 12) := box18909_15_gram47_leftRows.map Grid.ofRows
private theorem box18909_15_gram47_left_eq : splitChild? row18909Orientation.signs box18909_15_gram47_run0 0 0 1 9 (46746507445650) false = box18909_15_gram47_left := by decide +kernel

private def box18909_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram47_run0 0 0 1 9 (46746507445650) true).map Grid.toRows)
private def box18909_15_gram47_right : Option (Grid 12) := box18909_15_gram47_rightRows.map Grid.ofRows
private theorem box18909_15_gram47_right_eq : splitChild? row18909Orientation.signs box18909_15_gram47_run0 0 0 1 9 (46746507445650) true = box18909_15_gram47_right := by decide +kernel

private def box18909_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram47_left.bind (run row18909Orientation.signs 17 0x76936392854163906120321063979375619492532153814360925491539143919031))).map Grid.toRows)
private def box18909_15_gram48_run0 : Option (Grid 12) := box18909_15_gram48_run0Rows.map Grid.ofRows
private theorem box18909_15_gram48_run0_eq : (box18909_15_gram47_left.bind (run row18909Orientation.signs 17 0x76936392854163906120321063979375619492532153814360925491539143919031)) = box18909_15_gram48_run0 := by decide +kernel

private theorem box18909_15_gram48_run : box18909_15_gram47_left.bind (run row18909Orientation.signs 17 0x76936392854163906120321063979375619492532153814360925491539143919031) = box18909_15_gram48_run0 :=
  box18909_15_gram48_run0_eq

private def box18909_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram48_run0 0 0 5 9 (-9761923549460) false).map Grid.toRows)
private def box18909_15_gram48_left : Option (Grid 12) := box18909_15_gram48_leftRows.map Grid.ofRows
private theorem box18909_15_gram48_left_eq : splitChild? row18909Orientation.signs box18909_15_gram48_run0 0 0 5 9 (-9761923549460) false = box18909_15_gram48_left := by decide +kernel

private def box18909_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram48_run0 0 0 5 9 (-9761923549460) true).map Grid.toRows)
private def box18909_15_gram48_right : Option (Grid 12) := box18909_15_gram48_rightRows.map Grid.ofRows
private theorem box18909_15_gram48_right_eq : splitChild? row18909Orientation.signs box18909_15_gram48_run0 0 0 5 9 (-9761923549460) true = box18909_15_gram48_right := by decide +kernel

private def box18909_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram48_left.bind (run row18909Orientation.signs 8 0x93755391435174957195937554915391))).map Grid.toRows)
private def box18909_15_gram49_run0 : Option (Grid 12) := box18909_15_gram49_run0Rows.map Grid.ofRows
private theorem box18909_15_gram49_run0_eq : (box18909_15_gram48_left.bind (run row18909Orientation.signs 8 0x93755391435174957195937554915391)) = box18909_15_gram49_run0 := by decide +kernel

private theorem box18909_15_gram49_run : box18909_15_gram48_left.bind (run row18909Orientation.signs 8 0x93755391435174957195937554915391) = box18909_15_gram49_run0 :=
  box18909_15_gram49_run0_eq

private def box18909_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram49_run0 0 0 3 9 (-59261087303204) false).map Grid.toRows)
private def box18909_15_gram49_left : Option (Grid 12) := box18909_15_gram49_leftRows.map Grid.ofRows
private theorem box18909_15_gram49_left_eq : splitChild? row18909Orientation.signs box18909_15_gram49_run0 0 0 3 9 (-59261087303204) false = box18909_15_gram49_left := by decide +kernel

private def box18909_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram49_run0 0 0 3 9 (-59261087303204) true).map Grid.toRows)
private def box18909_15_gram49_right : Option (Grid 12) := box18909_15_gram49_rightRows.map Grid.ofRows
private theorem box18909_15_gram49_right_eq : splitChild? row18909Orientation.signs box18909_15_gram49_run0 0 0 3 9 (-59261087303204) true = box18909_15_gram49_right := by decide +kernel

private def box18909_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram49_left.bind (run row18909Orientation.signs 27 0x725321536172769121303210729692537253215361727691213032102153617276915031213032106397729671939253725321535391))).map Grid.toRows)
private def box18909_15_gram50_run0 : Option (Grid 12) := box18909_15_gram50_run0Rows.map Grid.ofRows
private theorem box18909_15_gram50_run0_eq : (box18909_15_gram49_left.bind (run row18909Orientation.signs 27 0x725321536172769121303210729692537253215361727691213032102153617276915031213032106397729671939253725321535391)) = box18909_15_gram50_run0 := by decide +kernel

private theorem box18909_15_gram50_run : box18909_15_gram49_left.bind (run row18909Orientation.signs 27 0x725321536172769121303210729692537253215361727691213032102153617276915031213032106397729671939253725321535391) = box18909_15_gram50_run0 :=
  box18909_15_gram50_run0_eq

private def box18909_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram50_run0 0 0 1 9 (38311439699626) false).map Grid.toRows)
private def box18909_15_gram50_left : Option (Grid 12) := box18909_15_gram50_leftRows.map Grid.ofRows
private theorem box18909_15_gram50_left_eq : splitChild? row18909Orientation.signs box18909_15_gram50_run0 0 0 1 9 (38311439699626) false = box18909_15_gram50_left := by decide +kernel

private def box18909_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram50_run0 0 0 1 9 (38311439699626) true).map Grid.toRows)
private def box18909_15_gram50_right : Option (Grid 12) := box18909_15_gram50_rightRows.map Grid.ofRows
private theorem box18909_15_gram50_right_eq : splitChild? row18909Orientation.signs box18909_15_gram50_run0 0 0 1 9 (38311439699626) true = box18909_15_gram50_right := by decide +kernel

private def box18909_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram50_left.bind (run row18909Orientation.signs 32 0x9853986285328231213032108596829621966195859461839853925365328132864082402130321082962196639561954253605265329831648086402130321042962196869564956395619585949853814360526532659163914351823150318670874085402130321021966194709381436172605276916591649154915391439140919031))).map Grid.toRows)
private def box18909_15_gram51_run0 : Option (Grid 12) := box18909_15_gram51_run0Rows.map Grid.ofRows
private theorem box18909_15_gram51_run0_eq : (box18909_15_gram50_left.bind (run row18909Orientation.signs 32 0x9853986285328231213032108596829621966195859461839853925365328132864082402130321082962196639561954253605265329831648086402130321042962196869564956395619585949853814360526532659163914351823150318670874085402130321021966194709381436172605276916591649154915391439140919031)) = box18909_15_gram51_run0 := by decide +kernel

private def box18909_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram51_run0.bind (run row18909Orientation.signs 32 0x98539862853282312130321085968296219661958594618398539253653281328640824021303210829621966395619542536052653298316480864021303210429621968695))).map Grid.toRows)
private def box18909_15_gram51_run32 : Option (Grid 12) := box18909_15_gram51_run32Rows.map Grid.ofRows
private theorem box18909_15_gram51_run32_eq : (box18909_15_gram51_run0.bind (run row18909Orientation.signs 32 0x98539862853282312130321085968296219661958594618398539253653281328640824021303210829621966395619542536052653298316480864021303210429621968695)) = box18909_15_gram51_run32 := by decide +kernel

private def box18909_15_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram51_run32.bind (run row18909Orientation.signs 3 0x985398628532))).map Grid.toRows)
private def box18909_15_gram51_run64 : Option (Grid 12) := box18909_15_gram51_run64Rows.map Grid.ofRows
private theorem box18909_15_gram51_run64_eq : (box18909_15_gram51_run32.bind (run row18909Orientation.signs 3 0x985398628532)) = box18909_15_gram51_run64 := by decide +kernel

private theorem box18909_15_gram51_run : box18909_15_gram50_left.bind (run row18909Orientation.signs 67 0x9853986285328231213032108596829621966195859461839853925365328132864082402130321082962196639561954253605265329831648086402130321042962196869564956395619585949853814360526532659163914351823150318670874085402130321021966194709381436172605276916591649154915391439140919031) = box18909_15_gram51_run64 :=
  run_from_eq row18909Orientation.signs 32 35 0x9853986285328231213032108596829621966195859461839853925365328132864082402130321082962196639561954253605265329831648086402130321042962196869564956395619585949853814360526532659163914351823150318670874085402130321021966194709381436172605276916591649154915391439140919031 box18909_15_gram51_run0_eq (run_from_eq row18909Orientation.signs 32 3 0x98539862853282312130321085968296219661958594618398539253653281328640824021303210829621966395619542536052653298316480864021303210429621968695 box18909_15_gram51_run32_eq (box18909_15_gram51_run64_eq))

def box18909_15_gram51 : Tree 12 := .close 67 0x9853986285328231213032108596829621966195859461839853925365328132864082402130321082962196639561954253605265329831648086402130321042962196869564956395619585949853814360526532659163914351823150318670874085402130321021966194709381436172605276916591649154915391439140919031
private theorem box18909_15_gram51_checked : box18909_15_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram51_run (by decide +kernel)

private def box18909_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram50_right.bind (run row18909Orientation.signs 19 0x7261762121303210729621967195619464937193925372536172635276916591539121303210))).map Grid.toRows)
private def box18909_15_gram52_run0 : Option (Grid 12) := box18909_15_gram52_run0Rows.map Grid.ofRows
private theorem box18909_15_gram52_run0_eq : (box18909_15_gram50_right.bind (run row18909Orientation.signs 19 0x7261762121303210729621967195619464937193925372536172635276916591539121303210)) = box18909_15_gram52_run0 := by decide +kernel

private theorem box18909_15_gram52_run : box18909_15_gram50_right.bind (run row18909Orientation.signs 19 0x7261762121303210729621967195619464937193925372536172635276916591539121303210) = box18909_15_gram52_run0 :=
  box18909_15_gram52_run0_eq

def box18909_15_gram52 : Tree 12 := .close 19 0x7261762121303210729621967195619464937193925372536172635276916591539121303210
private theorem box18909_15_gram52_checked : box18909_15_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram52_run (by decide +kernel)

def box18909_15_gram50 : Tree 12 := .split 27 0x725321536172769121303210729692537253215361727691213032102153617276915031213032106397729671939253725321535391 1 9 (38311439699626) box18909_15_gram51 box18909_15_gram52
private theorem box18909_15_gram50_checked : box18909_15_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram50_run box18909_15_gram50_left_eq box18909_15_gram50_right_eq box18909_15_gram51_checked box18909_15_gram52_checked

private def box18909_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram49_right.bind (run row18909Orientation.signs 32 0x725321536172769121303210649372939253725321536172769163918740854021303210729392537253215340312130321021536172769143515031213032105397729371932193709392537253))).map Grid.toRows)
private def box18909_15_gram53_run0 : Option (Grid 12) := box18909_15_gram53_run0Rows.map Grid.ofRows
private theorem box18909_15_gram53_run0_eq : (box18909_15_gram49_right.bind (run row18909Orientation.signs 32 0x725321536172769121303210649372939253725321536172769163918740854021303210729392537253215340312130321021536172769143515031213032105397729371932193709392537253)) = box18909_15_gram53_run0 := by decide +kernel

private def box18909_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram53_run0.bind (run row18909Orientation.signs 7 0x7253215361727691213032106493))).map Grid.toRows)
private def box18909_15_gram53_run32 : Option (Grid 12) := box18909_15_gram53_run32Rows.map Grid.ofRows
private theorem box18909_15_gram53_run32_eq : (box18909_15_gram53_run0.bind (run row18909Orientation.signs 7 0x7253215361727691213032106493)) = box18909_15_gram53_run32 := by decide +kernel

private theorem box18909_15_gram53_run : box18909_15_gram49_right.bind (run row18909Orientation.signs 39 0x725321536172769121303210649372939253725321536172769163918740854021303210729392537253215340312130321021536172769143515031213032105397729371932193709392537253) = box18909_15_gram53_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x725321536172769121303210649372939253725321536172769163918740854021303210729392537253215340312130321021536172769143515031213032105397729371932193709392537253 box18909_15_gram53_run0_eq (box18909_15_gram53_run32_eq)

private def box18909_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram53_run32 0 0 1 9 (38311439699626) false).map Grid.toRows)
private def box18909_15_gram53_left : Option (Grid 12) := box18909_15_gram53_leftRows.map Grid.ofRows
private theorem box18909_15_gram53_left_eq : splitChild? row18909Orientation.signs box18909_15_gram53_run32 0 0 1 9 (38311439699626) false = box18909_15_gram53_left := by decide +kernel

private def box18909_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram53_run32 0 0 1 9 (38311439699626) true).map Grid.toRows)
private def box18909_15_gram53_right : Option (Grid 12) := box18909_15_gram53_rightRows.map Grid.ofRows
private theorem box18909_15_gram53_right_eq : splitChild? row18909Orientation.signs box18909_15_gram53_run32 0 0 1 9 (38311439699626) true = box18909_15_gram53_right := by decide +kernel

private def box18909_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram53_left.bind (run row18909Orientation.signs 32 0x90839862983182318640213032102196827661837253617287328132769163915391823164808640213032108296649593758793729371932193985392537253814365726172605276916591539143914091435198318631903150318540213032106397867593758594619475937293719321939853925372538143617276916591649154916391539143914091903121303210))).map Grid.toRows)
private def box18909_15_gram54_run0 : Option (Grid 12) := box18909_15_gram54_run0Rows.map Grid.ofRows
private theorem box18909_15_gram54_run0_eq : (box18909_15_gram53_left.bind (run row18909Orientation.signs 32 0x90839862983182318640213032102196827661837253617287328132769163915391823164808640213032108296649593758793729371932193985392537253814365726172605276916591539143914091435198318631903150318540213032106397867593758594619475937293719321939853925372538143617276916591649154916391539143914091903121303210)) = box18909_15_gram54_run0 := by decide +kernel

private def box18909_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram54_run0.bind (run row18909Orientation.signs 32 0x908398629831823186402130321021968276618372536172873281327691639153918231648086402130321082966495937587937293719321939853925372538143657261726052769165915391439140914351))).map Grid.toRows)
private def box18909_15_gram54_run32 : Option (Grid 12) := box18909_15_gram54_run32Rows.map Grid.ofRows
private theorem box18909_15_gram54_run32_eq : (box18909_15_gram54_run0.bind (run row18909Orientation.signs 32 0x908398629831823186402130321021968276618372536172873281327691639153918231648086402130321082966495937587937293719321939853925372538143657261726052769165915391439140914351)) = box18909_15_gram54_run32 := by decide +kernel

private def box18909_15_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram54_run32.bind (run row18909Orientation.signs 10 0x9083986298318231864021303210219682766183))).map Grid.toRows)
private def box18909_15_gram54_run64 : Option (Grid 12) := box18909_15_gram54_run64Rows.map Grid.ofRows
private theorem box18909_15_gram54_run64_eq : (box18909_15_gram54_run32.bind (run row18909Orientation.signs 10 0x9083986298318231864021303210219682766183)) = box18909_15_gram54_run64 := by decide +kernel

private theorem box18909_15_gram54_run : box18909_15_gram53_left.bind (run row18909Orientation.signs 74 0x90839862983182318640213032102196827661837253617287328132769163915391823164808640213032108296649593758793729371932193985392537253814365726172605276916591539143914091435198318631903150318540213032106397867593758594619475937293719321939853925372538143617276916591649154916391539143914091903121303210) = box18909_15_gram54_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0x90839862983182318640213032102196827661837253617287328132769163915391823164808640213032108296649593758793729371932193985392537253814365726172605276916591539143914091435198318631903150318540213032106397867593758594619475937293719321939853925372538143617276916591649154916391539143914091903121303210 box18909_15_gram54_run0_eq (run_from_eq row18909Orientation.signs 32 10 0x908398629831823186402130321021968276618372536172873281327691639153918231648086402130321082966495937587937293719321939853925372538143657261726052769165915391439140914351 box18909_15_gram54_run32_eq (box18909_15_gram54_run64_eq))

def box18909_15_gram54 : Tree 12 := .close 74 0x90839862983182318640213032102196827661837253617287328132769163915391823164808640213032108296649593758793729371932193985392537253814365726172605276916591539143914091435198318631903150318540213032106397867593758594619475937293719321939853925372538143617276916591649154916391539143914091903121303210
private theorem box18909_15_gram54_checked : box18909_15_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram54_run (by decide +kernel)

private def box18909_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram53_right.bind (run row18909Orientation.signs 12 0x762121303210219671956194729371939253725353913210))).map Grid.toRows)
private def box18909_15_gram55_run0 : Option (Grid 12) := box18909_15_gram55_run0Rows.map Grid.ofRows
private theorem box18909_15_gram55_run0_eq : (box18909_15_gram53_right.bind (run row18909Orientation.signs 12 0x762121303210219671956194729371939253725353913210)) = box18909_15_gram55_run0 := by decide +kernel

private theorem box18909_15_gram55_run : box18909_15_gram53_right.bind (run row18909Orientation.signs 12 0x762121303210219671956194729371939253725353913210) = box18909_15_gram55_run0 :=
  box18909_15_gram55_run0_eq

def box18909_15_gram55 : Tree 12 := .close 12 0x762121303210219671956194729371939253725353913210
private theorem box18909_15_gram55_checked : box18909_15_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram55_run (by decide +kernel)

def box18909_15_gram53 : Tree 12 := .split 39 0x725321536172769121303210649372939253725321536172769163918740854021303210729392537253215340312130321021536172769143515031213032105397729371932193709392537253 1 9 (38311439699626) box18909_15_gram54 box18909_15_gram55
private theorem box18909_15_gram53_checked : box18909_15_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram53_run box18909_15_gram53_left_eq box18909_15_gram53_right_eq box18909_15_gram54_checked box18909_15_gram55_checked

def box18909_15_gram49 : Tree 12 := .split 8 0x93755391435174957195937554915391 3 9 (-59261087303204) box18909_15_gram50 box18909_15_gram53
private theorem box18909_15_gram49_checked : box18909_15_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram49_run box18909_15_gram49_left_eq box18909_15_gram49_right_eq box18909_15_gram50_checked box18909_15_gram53_checked

private def box18909_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram48_right.bind (run row18909Orientation.signs 1 0x5491))).map Grid.toRows)
private def box18909_15_gram56_run0 : Option (Grid 12) := box18909_15_gram56_run0Rows.map Grid.ofRows
private theorem box18909_15_gram56_run0_eq : (box18909_15_gram48_right.bind (run row18909Orientation.signs 1 0x5491)) = box18909_15_gram56_run0 := by decide +kernel

private theorem box18909_15_gram56_run : box18909_15_gram48_right.bind (run row18909Orientation.signs 1 0x5491) = box18909_15_gram56_run0 :=
  box18909_15_gram56_run0_eq

private def box18909_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram56_run0 0 0 3 9 (-54249781484593) false).map Grid.toRows)
private def box18909_15_gram56_left : Option (Grid 12) := box18909_15_gram56_leftRows.map Grid.ofRows
private theorem box18909_15_gram56_left_eq : splitChild? row18909Orientation.signs box18909_15_gram56_run0 0 0 3 9 (-54249781484593) false = box18909_15_gram56_left := by decide +kernel

private def box18909_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram56_run0 0 0 3 9 (-54249781484593) true).map Grid.toRows)
private def box18909_15_gram56_right : Option (Grid 12) := box18909_15_gram56_rightRows.map Grid.ofRows
private theorem box18909_15_gram56_right_eq : splitChild? row18909Orientation.signs box18909_15_gram56_run0 0 0 3 9 (-54249781484593) true = box18909_15_gram56_right := by decide +kernel

private def box18909_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram56_left.bind (run row18909Orientation.signs 32 0x729692537253215361727691213032107296925372532153617276912130321072969253725321536172769121303210729692532153617276912130321021536172769121303210729692537253215321303210215363975391))).map Grid.toRows)
private def box18909_15_gram57_run0 : Option (Grid 12) := box18909_15_gram57_run0Rows.map Grid.ofRows
private theorem box18909_15_gram57_run0_eq : (box18909_15_gram56_left.bind (run row18909Orientation.signs 32 0x729692537253215361727691213032107296925372532153617276912130321072969253725321536172769121303210729692532153617276912130321021536172769121303210729692537253215321303210215363975391)) = box18909_15_gram57_run0 := by decide +kernel

private def box18909_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram57_run0.bind (run row18909Orientation.signs 13 0x7296925372532153617276912130321072969253725321536172))).map Grid.toRows)
private def box18909_15_gram57_run32 : Option (Grid 12) := box18909_15_gram57_run32Rows.map Grid.ofRows
private theorem box18909_15_gram57_run32_eq : (box18909_15_gram57_run0.bind (run row18909Orientation.signs 13 0x7296925372532153617276912130321072969253725321536172)) = box18909_15_gram57_run32 := by decide +kernel

private theorem box18909_15_gram57_run : box18909_15_gram56_left.bind (run row18909Orientation.signs 45 0x729692537253215361727691213032107296925372532153617276912130321072969253725321536172769121303210729692532153617276912130321021536172769121303210729692537253215321303210215363975391) = box18909_15_gram57_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x729692537253215361727691213032107296925372532153617276912130321072969253725321536172769121303210729692532153617276912130321021536172769121303210729692537253215321303210215363975391 box18909_15_gram57_run0_eq (box18909_15_gram57_run32_eq)

private def box18909_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram57_run32 0 0 1 9 (38311439699626) false).map Grid.toRows)
private def box18909_15_gram57_left : Option (Grid 12) := box18909_15_gram57_leftRows.map Grid.ofRows
private theorem box18909_15_gram57_left_eq : splitChild? row18909Orientation.signs box18909_15_gram57_run32 0 0 1 9 (38311439699626) false = box18909_15_gram57_left := by decide +kernel

private def box18909_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram57_run32 0 0 1 9 (38311439699626) true).map Grid.toRows)
private def box18909_15_gram57_right : Option (Grid 12) := box18909_15_gram57_rightRows.map Grid.ofRows
private theorem box18909_15_gram57_right_eq : splitChild? row18909Orientation.signs box18909_15_gram57_run32 0 0 1 9 (38311439699626) true = box18909_15_gram57_right := by decide +kernel

private def box18909_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram57_left.bind (run row18909Orientation.signs 32 0x82968695986586949853853265328541823121303210829621538132983182318640213082968695649563958675859481948793985392536052653265916491405185419831503132108194619475939853215354915391))).map Grid.toRows)
private def box18909_15_gram58_run0 : Option (Grid 12) := box18909_15_gram58_run0Rows.map Grid.ofRows
private theorem box18909_15_gram58_run0_eq : (box18909_15_gram57_left.bind (run row18909Orientation.signs 32 0x82968695986586949853853265328541823121303210829621538132983182318640213082968695649563958675859481948793985392536052653265916491405185419831503132108194619475939853215354915391)) = box18909_15_gram58_run0 := by decide +kernel

private def box18909_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram58_run0.bind (run row18909Orientation.signs 12 0x829686959865869498538532653285418231213032108296))).map Grid.toRows)
private def box18909_15_gram58_run32 : Option (Grid 12) := box18909_15_gram58_run32Rows.map Grid.ofRows
private theorem box18909_15_gram58_run32_eq : (box18909_15_gram58_run0.bind (run row18909Orientation.signs 12 0x829686959865869498538532653285418231213032108296)) = box18909_15_gram58_run32 := by decide +kernel

private theorem box18909_15_gram58_run : box18909_15_gram57_left.bind (run row18909Orientation.signs 44 0x82968695986586949853853265328541823121303210829621538132983182318640213082968695649563958675859481948793985392536052653265916491405185419831503132108194619475939853215354915391) = box18909_15_gram58_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x82968695986586949853853265328541823121303210829621538132983182318640213082968695649563958675859481948793985392536052653265916491405185419831503132108194619475939853215354915391 box18909_15_gram58_run0_eq (box18909_15_gram58_run32_eq)

def box18909_15_gram58 : Tree 12 := .close 44 0x82968695986586949853853265328541823121303210829621538132983182318640213082968695649563958675859481948793985392536052653265916491405185419831503132108194619475939853215354915391
private theorem box18909_15_gram58_checked : box18909_15_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram58_run (by decide +kernel)

private def box18909_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram57_right.bind (run row18909Orientation.signs 16 0x3162635261526532659163912130321021966194617276916491539121303210))).map Grid.toRows)
private def box18909_15_gram59_run0 : Option (Grid 12) := box18909_15_gram59_run0Rows.map Grid.ofRows
private theorem box18909_15_gram59_run0_eq : (box18909_15_gram57_right.bind (run row18909Orientation.signs 16 0x3162635261526532659163912130321021966194617276916491539121303210)) = box18909_15_gram59_run0 := by decide +kernel

private theorem box18909_15_gram59_run : box18909_15_gram57_right.bind (run row18909Orientation.signs 16 0x3162635261526532659163912130321021966194617276916491539121303210) = box18909_15_gram59_run0 :=
  box18909_15_gram59_run0_eq

def box18909_15_gram59 : Tree 12 := .close 16 0x3162635261526532659163912130321021966194617276916491539121303210
private theorem box18909_15_gram59_checked : box18909_15_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram59_run (by decide +kernel)

def box18909_15_gram57 : Tree 12 := .split 45 0x729692537253215361727691213032107296925372532153617276912130321072969253725321536172769121303210729692532153617276912130321021536172769121303210729692537253215321303210215363975391 1 9 (38311439699626) box18909_15_gram58 box18909_15_gram59
private theorem box18909_15_gram57_checked : box18909_15_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram57_run box18909_15_gram57_left_eq box18909_15_gram57_right_eq box18909_15_gram58_checked box18909_15_gram59_checked

private def box18909_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram56_right.bind (run row18909Orientation.signs 32 0x725361727691405150212130321072939253725321536172769121303210729392537253215361727691213032107253215361727691213032109375859481947593729371939853925372532153539185415031213032109375859481947593985321535391))).map Grid.toRows)
private def box18909_15_gram60_run0 : Option (Grid 12) := box18909_15_gram60_run0Rows.map Grid.ofRows
private theorem box18909_15_gram60_run0_eq : (box18909_15_gram56_right.bind (run row18909Orientation.signs 32 0x725361727691405150212130321072939253725321536172769121303210729392537253215361727691213032107253215361727691213032109375859481947593729371939853925372532153539185415031213032109375859481947593985321535391)) = box18909_15_gram60_run0 := by decide +kernel

private def box18909_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram60_run0.bind (run row18909Orientation.signs 19 0x7253617276914051502121303210729392537253215361727691213032107293925372532153))).map Grid.toRows)
private def box18909_15_gram60_run32 : Option (Grid 12) := box18909_15_gram60_run32Rows.map Grid.ofRows
private theorem box18909_15_gram60_run32_eq : (box18909_15_gram60_run0.bind (run row18909Orientation.signs 19 0x7253617276914051502121303210729392537253215361727691213032107293925372532153)) = box18909_15_gram60_run32 := by decide +kernel

private theorem box18909_15_gram60_run : box18909_15_gram56_right.bind (run row18909Orientation.signs 51 0x725361727691405150212130321072939253725321536172769121303210729392537253215361727691213032107253215361727691213032109375859481947593729371939853925372532153539185415031213032109375859481947593985321535391) = box18909_15_gram60_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x725361727691405150212130321072939253725321536172769121303210729392537253215361727691213032107253215361727691213032109375859481947593729371939853925372532153539185415031213032109375859481947593985321535391 box18909_15_gram60_run0_eq (box18909_15_gram60_run32_eq)

private def box18909_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram60_run32 0 0 1 9 (38311439699626) false).map Grid.toRows)
private def box18909_15_gram60_left : Option (Grid 12) := box18909_15_gram60_leftRows.map Grid.ofRows
private theorem box18909_15_gram60_left_eq : splitChild? row18909Orientation.signs box18909_15_gram60_run32 0 0 1 9 (38311439699626) false = box18909_15_gram60_left := by decide +kernel

private def box18909_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram60_run32 0 0 1 9 (38311439699626) true).map Grid.toRows)
private def box18909_15_gram60_right : Option (Grid 12) := box18909_15_gram60_rightRows.map Grid.ofRows
private theorem box18909_15_gram60_right_eq : splitChild? row18909Orientation.signs box18909_15_gram60_run32 0 0 1 9 (38311439699626) true = box18909_15_gram60_right := by decide +kernel

private def box18909_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram60_left.bind (run row18909Orientation.signs 32 0x986298328231864021303210829681969853925321536032639153914051983186312130321086956495867593756375859481946194879375939853215376916591649154916391539198318540))).map Grid.toRows)
private def box18909_15_gram61_run0 : Option (Grid 12) := box18909_15_gram61_run0Rows.map Grid.ofRows
private theorem box18909_15_gram61_run0_eq : (box18909_15_gram60_left.bind (run row18909Orientation.signs 32 0x986298328231864021303210829681969853925321536032639153914051983186312130321086956495867593756375859481946194879375939853215376916591649154916391539198318540)) = box18909_15_gram61_run0 := by decide +kernel

private def box18909_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram61_run0.bind (run row18909Orientation.signs 7 0x9862983282318640213032108296))).map Grid.toRows)
private def box18909_15_gram61_run32 : Option (Grid 12) := box18909_15_gram61_run32Rows.map Grid.ofRows
private theorem box18909_15_gram61_run32_eq : (box18909_15_gram61_run0.bind (run row18909Orientation.signs 7 0x9862983282318640213032108296)) = box18909_15_gram61_run32 := by decide +kernel

private theorem box18909_15_gram61_run : box18909_15_gram60_left.bind (run row18909Orientation.signs 39 0x986298328231864021303210829681969853925321536032639153914051983186312130321086956495867593756375859481946194879375939853215376916591649154916391539198318540) = box18909_15_gram61_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x986298328231864021303210829681969853925321536032639153914051983186312130321086956495867593756375859481946194879375939853215376916591649154916391539198318540 box18909_15_gram61_run0_eq (box18909_15_gram61_run32_eq)

def box18909_15_gram61 : Tree 12 := .close 39 0x986298328231864021303210829681969853925321536032639153914051983186312130321086956495867593756375859481946194879375939853215376916591649154916391539198318540
private theorem box18909_15_gram61_checked : box18909_15_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram61_run (by decide +kernel)

private def box18909_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram60_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769164915391))).map Grid.toRows)
private def box18909_15_gram62_run0 : Option (Grid 12) := box18909_15_gram62_run0Rows.map Grid.ofRows
private theorem box18909_15_gram62_run0_eq : (box18909_15_gram60_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769164915391)) = box18909_15_gram62_run0 := by decide +kernel

private theorem box18909_15_gram62_run : box18909_15_gram60_right.bind (run row18909Orientation.signs 8 0x31202196619492536172769164915391) = box18909_15_gram62_run0 :=
  box18909_15_gram62_run0_eq

def box18909_15_gram62 : Tree 12 := .close 8 0x31202196619492536172769164915391
private theorem box18909_15_gram62_checked : box18909_15_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram62_run (by decide +kernel)

def box18909_15_gram60 : Tree 12 := .split 51 0x725361727691405150212130321072939253725321536172769121303210729392537253215361727691213032107253215361727691213032109375859481947593729371939853925372532153539185415031213032109375859481947593985321535391 1 9 (38311439699626) box18909_15_gram61 box18909_15_gram62
private theorem box18909_15_gram60_checked : box18909_15_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram60_run box18909_15_gram60_left_eq box18909_15_gram60_right_eq box18909_15_gram61_checked box18909_15_gram62_checked

def box18909_15_gram56 : Tree 12 := .split 1 0x5491 3 9 (-54249781484593) box18909_15_gram57 box18909_15_gram60
private theorem box18909_15_gram56_checked : box18909_15_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram56_run box18909_15_gram56_left_eq box18909_15_gram56_right_eq box18909_15_gram57_checked box18909_15_gram60_checked

def box18909_15_gram48 : Tree 12 := .split 17 0x76936392854163906120321063979375619492532153814360925491539143919031 5 9 (-9761923549460) box18909_15_gram49 box18909_15_gram56
private theorem box18909_15_gram48_checked : box18909_15_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram48_run box18909_15_gram48_left_eq box18909_15_gram48_right_eq box18909_15_gram49_checked box18909_15_gram56_checked

private def box18909_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram47_right.bind (run row18909Orientation.signs 32 0x729192617261763176216321213032107296219661946493619392537253635265912130321021969375619465936493617263527691659163915391213032107296937561947693649361939253725321536392539143914351639021303210719593759253215360927591549153919031))).map Grid.toRows)
private def box18909_15_gram63_run0 : Option (Grid 12) := box18909_15_gram63_run0Rows.map Grid.ofRows
private theorem box18909_15_gram63_run0_eq : (box18909_15_gram47_right.bind (run row18909Orientation.signs 32 0x729192617261763176216321213032107296219661946493619392537253635265912130321021969375619465936493617263527691659163915391213032107296937561947693649361939253725321536392539143914351639021303210719593759253215360927591549153919031)) = box18909_15_gram63_run0 := by decide +kernel

private def box18909_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram63_run0.bind (run row18909Orientation.signs 25 0x7291926172617631762163212130321072962196619464936193925372536352659121303210219693756194659364936172))).map Grid.toRows)
private def box18909_15_gram63_run32 : Option (Grid 12) := box18909_15_gram63_run32Rows.map Grid.ofRows
private theorem box18909_15_gram63_run32_eq : (box18909_15_gram63_run0.bind (run row18909Orientation.signs 25 0x7291926172617631762163212130321072962196619464936193925372536352659121303210219693756194659364936172)) = box18909_15_gram63_run32 := by decide +kernel

private theorem box18909_15_gram63_run : box18909_15_gram47_right.bind (run row18909Orientation.signs 57 0x729192617261763176216321213032107296219661946493619392537253635265912130321021969375619465936493617263527691659163915391213032107296937561947693649361939253725321536392539143914351639021303210719593759253215360927591549153919031) = box18909_15_gram63_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x729192617261763176216321213032107296219661946493619392537253635265912130321021969375619465936493617263527691659163915391213032107296937561947693649361939253725321536392539143914351639021303210719593759253215360927591549153919031 box18909_15_gram63_run0_eq (box18909_15_gram63_run32_eq)

def box18909_15_gram63 : Tree 12 := .close 57 0x729192617261763176216321213032107296219661946493619392537253635265912130321021969375619465936493617263527691659163915391213032107296937561947693649361939253725321536392539143914351639021303210719593759253215360927591549153919031
private theorem box18909_15_gram63_checked : box18909_15_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram63_run (by decide +kernel)

def box18909_15_gram47 : Tree 12 := .split 1 0x9253 1 9 (46746507445650) box18909_15_gram48 box18909_15_gram63
theorem box18909_15_gram47_checked : box18909_15_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram47_run box18909_15_gram47_left_eq box18909_15_gram47_right_eq box18909_15_gram48_checked box18909_15_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
