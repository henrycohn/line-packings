module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Box08

/-! # Ordered-face row 30658

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30658 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30658_0) (.split (206004498580110) (box30658_1) (box30658_2))) (.split (208221114021707) (.split (207482242207841) (box30658_3) (box30658_4)) (.split (208959985835573) (.split (208590549928640) (box30658_5) (box30658_6)) (.split (209329421742506) (box30658_7) (box30658_8))))

theorem tree30658_checked : tree30658.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30658_0_checked (CoherenceTree.withAngles_split_of box30658_1_checked box30658_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30658_3_checked box30658_4_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30658_5_checked box30658_6_checked) (CoherenceTree.withAngles_split_of box30658_7_checked box30658_8_checked))))

def case30658 : FaceCase 12 Order12.bounds tab12 where
  index := 30658
  code := ⟨"12 bcd,aef,agh,aij,bjH,bklg,cflJ,cEKi,dhKL,dGe,fHIl,fkIg",12,0x485000a10002140404008410400404045,[0x4628405,0x6838805,0x2448c05,0x79a4615,0x35b4a15,0x57c4e15,0xaa3d025,0x9755635,0xe4cd845,0xd921e55,0x126de065,0x11b32675,0x5a8a3,0x32ca3,0x5dab3,0x56eb3,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩
  orientation := row30658Orientation
  cuts := row30658Cuts
  tree := tree30658
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30658_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
