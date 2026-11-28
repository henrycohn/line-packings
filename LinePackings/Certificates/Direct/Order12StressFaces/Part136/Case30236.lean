module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30236

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30236Code : RotationCode := ⟨"12 bcd,aef,afg,aghi,bjHk,bklc,cJhd,dgEK,dKL,eLG,eHIf,fIJ",12,0x281000a14002100004049001401404045,[0x228404,0x330804,0x912bc0c07,0x1e369a4617,0x1aca14,0x2b4e14,0x551024,0x4d5634,0xc9d9445,0xbbc9a55,0x39863,0x855c64,0x35e73,0x7d2274,0x51e83,0x7b6484,0x9b1c94,0x3aa93,0xb468a4,0xac2eb4]⟩

def row30236Orientation : OrientationData 12 := .signed 0x122841000000000000000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,19,16,23,0⟩,⟨2,9,23,18,0⟩,⟨2,15,18,8,0⟩,⟨6,14,8,20,2⟩,⟨6,18,20,10,2⟩,⟨8,3,22,19,1⟩,⟨8,16,19,12,4⟩,⟨1,10,12,6,0⟩,⟨11,17,14,21,6⟩,⟨19,7,21,11,3⟩,⟨9,5,5,13,1⟩,⟨9,4,11,5,1⟩,⟨15,12,13,15,7⟩,⟨14,13,15,20,7⟩]

def row30236Cuts : List (AngleCut 12) := [.sector ⟨6, [0, 12, 14, 16], 2⟩,
    .sector ⟨8, [2, 18, 15, 20], 2⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .sector ⟨20, [15, 17, 10, 8], 2⟩]

def tree30236 : CoherenceTree 12 := .box (.split 0 0x0 1 2 (146336545161968) (.close 7 0x5170715075205071705150212170) (.close 5 0x20717251702121707120))

set_option maxHeartbeats 2000000 in
theorem tree30236_checked : tree30236.withAngles (PackedGram.pattern row30236Code.edges)
    (row30236Orientation : OrientationData 12).signs row30236Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30236 : FaceCase 12 Order12.bounds tab12 where
  index := 30236
  code := row30236Code
  orientation := row30236Orientation
  cuts := row30236Cuts
  tree := tree30236
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
