module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case29251 : FaceCase 12 Order12.bounds tab12 where
  index := 29251
  code := ⟨"12 bcd,adef,aghi,aijeb,bdkf,bekg,cfk,ckJ,cld,dlH,eLhgf,iKj",12,0x940000154008040005000410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x751844,0x85aa93cdc48,0x6d5e54,0x7c8c8a5e258,0x95a064,0x8de674,0x2a883,0x55693,0x328a3,0x55ab3,0x9de8e4,0xada4f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨4, [14, 16, 0, 12], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨20, [8, 23, 14, 12, 10], 2⟩,
    .sector ⟨22, [16, 21, 18], 1⟩,
    .sector ⟨22, [21, 18, 16], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,20,10,2⟩]
  tree := .box (.close 4 0x87a1a891a9418740)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29252 : FaceCase 12 Order12.bounds tab12 where
  index := 29252
  code := ⟨"12 bcd,adef,aghi,aijeb,bdkf,bekg,cfkJ,cJl,cld,dGH,eLgf,hKi",12,0x85000005400a040005000410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x74d844,0x859c44,0x6c9e54,0x7de254,0x24dada066,0x114bbe466,0x26eb55276,0x237a32676,0x2a883,0x55693,0x328a3,0x55ab3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨12, [4, 10, 20, 19], 2⟩,
    .sector ⟨12, [20, 19, 4, 10], 1⟩,
    .sector ⟨14, [4, 19, 22], 1⟩,
    .sector ⟨22, [21, 16, 14], 1⟩,
    .fan ⟨10,2,8,20⟩]
  tree := .box (.close 4 0xa98292a1a891a941)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29274 : FaceCase 12 Order12.bounds tab12 where
  index := 29274
  code := ⟨"12 bcd,adef,aghi,aijeb,bdkf,belg,cfh,cgKi,chLd,dLk,ejH,fIJ",12,0x281001204000040405040410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x41c43,0x35e53,0x3e253,0x95e064,0x452464,0x9d5274,0x8da674,0x1568be886,0x2ae85d696,0x18eaceca6,0x2f2a3dab6]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 3⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨6, [18, 8, 2, 0, 16], 2⟩,
    .sector ⟨8, [2, 6, 20, 10], 2⟩,
    .sector ⟨14, [4, 12, 21, 16], 2⟩,
    .sector ⟨14, [21, 16, 4, 12], 1⟩]
  tree := .box (.close 5 0xa082a072a891a091a041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29275 : FaceCase 12 Order12.bounds tab12 where
  index := 29275
  code := ⟨"12 bcd,adef,aghi,aijeb,bdkf,belg,cflh,cglK,cjd,diLk,ejH,fJhg",12,0x215001204010040005040410410444145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x84aeb4d5c48,0x35e53,0x7d10ab4e258,0x4a063,0x452464,0x9d5274,0x46673,0x32ca3,0x5dab3,0x3acc3,0x5ded3,0xacece4,0xbca8f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 1⟩,
    .sector ⟨4, [12, 14, 16, 0], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨8, [2, 6, 20, 10], 2⟩,
    .sector ⟨10, [2, 8, 22, 12], 3⟩,
    .sector ⟨10, [8, 22, 12, 2], 2⟩,
    .sector ⟨14, [12, 22, 21, 4], 2⟩,
    .sector ⟨18, [16, 23, 20, 6], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 2 0xa6818640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29535 : FaceCase 12 Order12.bounds tab12 where
  index := 29535
  code := ⟨"12 bcd,adef,aghi,ajeb,bdHkf,bekg,cfk,cEli,chlj,dil,eLgf,hKji",12,0x950000054010040401008410410444145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x20c23,0x29023,0x1d233,0x25633,0x724f3bd1848,0x41c43,0x6d6d2321e58,0x3e253,0xa5de84,0x2a883,0x55693,0x75aa94,0x328a3,0x55ab3,0x42ce3,0x5e2f3,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨8, [6, 15, 20, 10, 2], 1⟩,
    .sector ⟨16, [4, 14, 22, 18], 2⟩,
    .sector ⟨18, [6, 16, 22], 2⟩]
  tree := .box (.close 2 0xb3723270)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29574 : FaceCase 12 Order12.bounds tab12 where
  index := 29574
  code := ⟨"12 bcd,adef,aghi,ajeb,bdIk,blg,cflh,cglkJ,cJE,dHI,ehl,fkhg",12,0x415000104028040021040410400444145,[0x4628405,0x349f54c0808,0x8c03,0x1c613,0x35b4a15,0x2c51474ce18,0x20c23,0xab51025,0x1d233,0x9add635,0x39843,0x84dc44,0x35e53,0x7ca254,0x446464,0x9c1274,0x32ca3,0x5dab3,0x3acc3,0x5ded3,0x52ce3,0x5eaf3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨16, [4, 19, 9], 2⟩,
    .sector ⟨20, [8, 14, 22], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨12,10,22,14⟩]
  tree := .box (.close 4 0x7054504354707420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29852 : FaceCase 12 Order12.bounds tab12 where
  index := 29852
  code := ⟨"12 bcd,adef,aghi,ajkeb,bdIf,beIl,cJKh,cgKi,chEFL,dLGk,djGH,fIJ",12,0x2810012810020404a1040400410444145,[0x1193b28407,0xd2bc0806,0x8c03,0x1c613,0xd77934a17,0xb1b4ce16,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x41c43,0x35e53,0x3e253,0x52463,0x88be865,0x15741275,0x4ea73,0x2a283,0x41693,0x5a2a3,0x42eb3,0x566c3,0x3aac3,0x51ed3,0x4a8d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 3⟩,
    .sector ⟨10, [2, 8, 17, 22], 3⟩,
    .sector ⟨12, [4, 19, 21, 14], 1⟩,
    .sector ⟨14, [21, 16, 4, 12], 1⟩,
    .sector ⟨16, [4, 14, 9, 11, 23], 4⟩,
    .sector ⟨18, [23, 13, 20, 6], 2⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨14,16,4,12⟩]
  tree := .box (.close 4 0xba82a872a862b291)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29853 : FaceCase 12 Order12.bounds tab12 where
  index := 29853
  code := ⟨"12 bcd,adef,aghi,ajkeb,bdIf,beIl,clJKh,cgKi,chEF,dLGk,djGH,fJg",12,0x2050012810020404a1040400410444145,[0x8cb28406,0x1a575c0807,0x8c03,0x1c613,0x6bbb4a16,0x162ab4ce17,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x41c43,0x35e53,0x3e253,0x52463,0x88be865,0x15741275,0x4ea73,0x2a283,0x41693,0x566c3,0x3aac3,0x4ecc3,0x51ed3,0x5e4d3,0x4a8d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 1⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 2⟩,
    .sector ⟨6, [18, 20, 8, 2, 0], 2⟩,
    .sector ⟨6, [20, 8, 2, 0, 18], 1⟩,
    .sector ⟨12, [4, 22, 19, 21, 14], 2⟩,
    .sector ⟨16, [4, 14, 9, 11], 2⟩,
    .sector ⟨16, [14, 9, 11, 4], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,4,12,21⟩,
    .fan ⟨20,18,13,15⟩]
  tree := .box (.close 4 0x947242a07490a420)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case29937 : FaceCase 12 Order12.bounds tab12 where
  index := 29937
  code := ⟨"12 bcd,adef,aghi,ajkeb,bdkIf,beg,cfJh,cgJl,clE,dGH,dLe,hKi",12,0x85000000500a040021040410410444145,[0x4628405,0x349ab4c0808,0x8c03,0x1c613,0x35b4a15,0x2c50a64ce18,0x20c23,0x29023,0x1d233,0x25633,0x39843,0x859c44,0x35e53,0x7de254,0x14bbe465,0x22863,0x55273,0x1375aa75,0x8de884,0xada094,0x3a6c3,0x49ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 18, 20, 8, 2], 2⟩,
    .sector ⟨8, [20, 17, 10, 2, 6], 2⟩,
    .sector ⟨12, [10, 19, 14, 4], 2⟩,
    .fan ⟨8,2,6,20⟩,
    .fan ⟨8,10,2,6⟩]
  tree := .box (.close 3 0xa075a05350a1)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case30639 : FaceCase 12 Order12.bounds tab12 where
  index := 30639
  code := ⟨"12 bcd,aef,afgh,aijk,bklH,bIgc,cfIh,cgLE,dFGj,dilk,djle,ekjH",12,0x520401005010040284048410401404045,[0x228404,0x341634b8808,0x2450c05,0x7aa4615,0x1aca14,0x2bd02544e18,0x31443,0x39843,0x2da53,0x35e53,0x4a063,0x52463,0x46673,0x4ea73,0x5a883,0x3ec83,0x5dc93,0x56e93,0x322a3,0x41ab3,0xebce2c5,0x10959ed5,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨12, [17, 14, 4, 10], 1⟩,
    .fan ⟨12,4,10,17⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨18,22,20,6⟩,
    .fan ⟨18,20,6,16⟩,
    .fan ⟨22,8,20,18⟩,
    .fan ⟨22,15,8,20⟩]
  tree := .box (.close 7 0xb8a7b89797b497a4b8a387628752)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case30756 : FaceCase 12 Order12.bounds tab12 where
  index := 30756
  code := ⟨"12 bcd,aefg,aghi,aijk,bHlf,beKg,bfKc,cELi,chLjd,diLk,djFG,eHIJ",12,0x2a04010a1010040405008410510404045,[0x230404,0x340804,0x121e56d0c08,0x3d584724618,0x1b4a14,0x2c4e14,0x29023,0x31423,0x25633,0x2da33,0x41c43,0x3e253,0x4a063,0x52463,0x46673,0x4ea73,0x59e83,0xaacec85,0x17951695,0x3ae93,0x32aa3,0x51ab3,0x42ee3,0x5a2f3,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 8, 10, 12], 2⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨8, [15, 22, 10, 2], 2⟩,
    .sector ⟨16, [14, 23, 18, 6, 4], 3⟩,
    .sector ⟨20, [6, 18, 11, 13], 2⟩]
  tree := .box (.close 1 0x7530)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
