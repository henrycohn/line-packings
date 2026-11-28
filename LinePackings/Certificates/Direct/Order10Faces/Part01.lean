module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Ordered-face Gram exclusions for 10 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def case3123 : FaceCase 10 Order10.bounds tab10 where
  index := 3123
  code := ⟨"10 bcd,ade,afg,aghib,bijHf,ceH,cJhd,dgJEF,dje,eiGH",10,0x1a100014069001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32713bd447,0x2dc6849a57,0x39863,0x35e73,0x29e83,0x4a083,0x3e483,0x39693,0x4dc93,0x46693,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .fan ⟨18,15,8,16⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3126 : FaceCase 10 Order10.bounds tab10 where
  index := 3126
  code := ⟨"10 bcd,ade,afg,aghib,bijf,ceH,cJd,dJF,dje,eiGH",10,0x1a100014021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32713bd447,0x2dc6849a57,0x74d864,0x6c9e74,0x4a083,0x53e484,0x9b9694,0x46693]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨18, [16, 13, 15, 8], 2⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3129 : FaceCase 10 Order10.bounds tab10 where
  index := 3129
  code := ⟨"10 bcd,ade,afg,aghib,bijf,ceH,cJhd,dgJF,dje,eiGH",10,0x1a100014061001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32713bd447,0x2dc6849a57,0x39863,0x35e73,0x4a083,0x53e484,0x9b9694,0x46693,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨18, [16, 13, 15, 8], 2⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3678 : FaceCase 10 Order10.bounds tab10 where
  index := 3678
  code := ⟨"10 bcd,ade,afg,ahGib,bijf,ceH,cHDI,dJFG,dGje,eiH",10,0x181002140a1002411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x41a63,0x35c63,0x3d873,0x32273,0x4a083,0x53e484,0x9b9694,0x46693]⟩
  orientation := .signed 0x411608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,14,16,8,2⟩,⟨15,5,18,15,1⟩,⟨8,12,15,12,4⟩,⟨1,13,12,17,0⟩,⟨1,17,17,19,0⟩,⟨1,16,19,14,0⟩,⟨1,11,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨13,7,7,17,3⟩]
  cuts := [.sector ⟨6, [0, 14, 13, 16, 2], 2⟩,
    .sector ⟨6, [0, 14, 13, 16, 2], 3⟩]
  tree := .box (.close 1 0x8360)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3680 : FaceCase 10 Order10.bounds tab10 where
  index := 3680
  code := ⟨"10 bcd,ade,afg,ahGib,bijf,ceHg,cfHDI,dJFG,dGje,eiH",10,0x181002140a1012411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x41a63,0x35c63,0x3d873,0x32273,0x4a083,0x53e484,0x9b9694,0x46693,0x31ea3,0x39ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 13, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 13, 16, 2], 2⟩,
    .sector ⟨6, [0, 14, 13, 16, 2], 3⟩,
    .sector ⟨6, [14, 13, 16, 2, 0], 3⟩,
    .sector ⟨6, [13, 16, 2, 0, 14], 2⟩,
    .sector ⟨6, [16, 2, 0, 14, 13], 1⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 3⟩,
    .sector ⟨10, [8, 15, 12, 4], 2⟩,
    .sector ⟨12, [10, 15, 7, 17, 4], 3⟩,
    .sector ⟨14, [19, 11, 13, 6], 1⟩,
    .sector ⟨14, [19, 11, 13, 6], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 2⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .fan ⟨12,15,7,17⟩,
    .fan ⟨14,11,13,6⟩]
  tree := .box (.close 33 0x509495649064506464919561946140616480956096406140641050875064709160914061916461937093518396719061648091608196409691649064619390714061)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3685 : FaceCase 10 Order10.bounds tab10 where
  index := 3685
  code := ⟨"10 bcd,ade,afg,ahGib,bijf,cejH,cHDI,dJFG,dGje,eiHf",10,0x185002140a1002411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x41a63,0x35c63,0x3d873,0x32273,0x4a083,0x2a483,0x4d693,0x46693,0x3e4a3,0x4dcb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 13, 16, 2, 0], 3⟩,
    .sector ⟨6, [13, 16, 2, 0, 14], 2⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .fan ⟨18,15,10,8⟩]
  tree := .box (.close 1 0x7641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3687 : FaceCase 10 Order10.bounds tab10 where
  index := 3687
  code := ⟨"10 bcd,ade,afg,ahGib,bijf,cejHg,cfHDI,dJFG,dGje,eiHf",10,0x185002140a1012411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x41a63,0x35c63,0x3d873,0x32273,0x4a083,0x2a483,0x4d693,0x46693,0x31ea3,0x3e4a3,0x39ab3,0x4dcb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 13, 16, 2, 0], 3⟩,
    .sector ⟨6, [13, 16, 2, 0, 14], 2⟩,
    .sector ⟨10, [8, 18, 15, 12, 4], 2⟩,
    .sector ⟨10, [8, 18, 15, 12, 4], 3⟩]
  tree := .box (.close 1 0x7641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3689 : FaceCase 10 Order10.bounds tab10 where
  index := 3689
  code := ⟨"10 bcd,ade,afg,ahGib,bijf,cejg,cfHDI,dJG,dGje,eiHf",10,0x18500214081012411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x41a63,0x35c63,0x3d873,0x32273,0x4a083,0x2a483,0x4d693,0x46693,0x63e4a4,0x9b9ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 13, 16, 2, 0], 3⟩,
    .sector ⟨6, [13, 16, 2, 0, 14], 2⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .sector ⟨18, [8, 16, 15, 10], 2⟩]
  tree := .box (.close 1 0x7641)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4281 : FaceCase 10 Order10.bounds tab10 where
  index := 4281
  code := ⟨"10 bcd,ade,afg,ahib,bijf,ceHg,cfHI,dJFG,dGje,eiH",10,0x181002140a1010411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x53e484,0x9b9694,0x46693,0x31ea3,0x39ab3]⟩
  orientation := .signed 0x1d3888000000000009410d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d160800000000000899c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580308000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000000000408010000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,5,18,15,1⟩,⟨13,16,15,10,8⟩,⟨1,11,12,17,0⟩,⟨1,15,17,19,0⟩,⟨1,14,19,14,0⟩,⟨10,17,14,13,6⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨5,4,5,1,3⟩,⟨11,7,7,17,3⟩]
  cuts := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨12, [15, 17, 4, 10], 1⟩,
    .sector ⟨14, [19, 11, 13, 6], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 2⟩,
    .sector ⟨16, [6, 13, 18, 8], 3⟩,
    .sector ⟨16, [13, 18, 8, 6], 2⟩,
    .sector ⟨18, [8, 16, 15], 2⟩,
    .sector ⟨18, [16, 15, 8], 1⟩]
  tree := .box (.close 6 0x304140877063749863874396)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4304 : FaceCase 10 Order10.bounds tab10 where
  index := 4304
  code := ⟨"10 bcd,ade,afg,ahib,bijf,cejH,cHI,dJFG,dGje,eiHf",10,0x185002140a1000411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x63d444,0x5b9a54,0x835c64,0x7b2274,0x4a083,0x2a483,0x4d693,0x46693,0x3e4a3,0x4dcb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨12, [15, 17, 4], 1⟩,
    .sector ⟨18, [8, 16, 15, 10], 2⟩,
    .sector ⟨18, [16, 15, 10, 8], 1⟩]
  tree := .box (.close 2 0x81748173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4322 : FaceCase 10 Order10.bounds tab10 where
  index := 4322
  code := ⟨"10 bcd,ade,afg,ahib,bijf,cejHg,cfHI,dJFG,dGje,eiHf",10,0x185002140a1010411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x2a483,0x4d693,0x46693,0x31ea3,0x3e4a3,0x39ab3,0x4dcb3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨10, [4, 8, 18, 15, 12], 2⟩,
    .sector ⟨10, [4, 8, 18, 15, 12], 3⟩]
  tree := .box (.close 1 0x9271)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4325 : FaceCase 10 Order10.bounds tab10 where
  index := 4325
  code := ⟨"10 bcd,ade,afg,ahib,bijf,cejg,cfHI,dJG,dGje,eiHf",10,0x18500214081010411004145,[0x4520405,0x19d38b0807,0x8c03,0x1c613,0x34aca15,0x15b093ce17,0x440c24,0x3c5234,0x31443,0x2da53,0x835c64,0x7b2274,0x4a083,0x2a483,0x4d693,0x46693,0x63e4a4,0x9b9ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨10, [4, 8, 18, 12], 2⟩,
    .sector ⟨12, [4, 10, 15, 17], 2⟩]
  tree := .box (.close 1 0x9271)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
